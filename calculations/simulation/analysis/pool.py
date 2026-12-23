"""Pool raw blocks into observables per simulation point, with block jackknife covariances and bootstrap replicas."""
import collections
import numpy as np
import collect as C

LOC = ["m", "chi", "me", "mn", "e", "n", "chi3", "mme", "mee", "mmn", "men", "chi4", "cee", "en"]


class Point:
    """all blocks of one simulation point, brought to a common reference (M0,E0,N0)"""

    def __init__(self, tag, hdrs, recs):
        h0 = hdrs[0][0]
        self.tag, self.h0 = tag, h0
        self.beta, self.h, self.L, self.V, self.absflag = h0["beta"], h0["h"], h0["L"], h0["V"], h0["absflag"]
        for h, _ in hdrs:
            assert (h["beta"], h["h"], h["V"], h["D"]) == (h0["beta"], h0["h"], h0["V"], h0["D"]), tag
        S = []
        for (h, k), r in zip(hdrs, recs):
            S.append(np.concatenate([C.shift_local(r[:, :21], h["M0"] - h0["M0"], h["E0"] - h0["E0"], h["N0"] - h0["N0"]),
                                     C.shift_sw(r[:, 21:33], h["M0"] - h0["M0"]), r[:, 33:36]], axis=1))
        self.S = np.concatenate(S)
        self.nruns = len(recs)
        self.wall = self.S[:, 35].sum()
        self.neg = self.S[:, 34].sum()
        self.weights()

    def raw(self, s):
        h0 = self.h0
        L = C.cum_local(s[..., :21], h0["M0"], h0["E0"], h0["N0"], self.V)
        r = {k: L[k] for k in LOC}
        if self.S[:, 21].sum() > 0:
            I = C.cum_sw(s[..., 21:33], h0["M0"], self.V)
            for k in ("m", "chi", "chi3", "chi4"):
                r["i" + k] = I[k]
        return r

    def jack(self, fn):
        tot = self.S.sum(0)
        n = len(self.S)
        full = fn(tot[None])
        jk = fn(tot[None] - self.S)
        return {k: v[0] for k, v in full.items()}, jk, n

    def weights(self):
        """optimal combination of the local and the cluster-improved estimators (fixed weights per point)"""
        full, jk, n = self.jack(self.raw)
        self.w = {}
        if "im" in full:
            for k in ("m", "chi", "chi3", "chi4"):
                a, b = jk[k] - jk[k].mean(), jk["i" + k] - jk["i" + k].mean()
                va, vb, c = (a * a).mean(), (b * b).mean(), (a * b).mean()
                d = va + vb - 2 * c
                w = (vb - c) / d if d > 0 else 0.0
                self.w[k] = float(np.clip(w, 0, 1))
                if self.absflag:
                    self.w[k] = 1.0

    def obs(self, s):
        r = self.raw(s)
        o = {k: r[k] for k in LOC}
        for k, w in self.w.items():
            o[k] = w * r[k] + (1 - w) * r["i" + k]
        return o

    def table(self, names):
        """values and jackknife covariance of the named observables"""
        full, jk, n = self.jack(self.obs)
        v = np.array([full[k] for k in names])
        J = np.array([jk[k] for k in names])
        J = J - J.mean(1, keepdims=True)
        return v, (n - 1) / n * J @ J.T, n

    def boot(self, names, rng, nb):
        """nb bootstrap replicas (resampled blocks) -> array [nb, len(names)]"""
        n = len(self.S)
        W = rng.multinomial(n, np.full(n, 1.0 / n), size=nb).astype(float)
        o = self.obs(W @ self.S)
        return np.stack([o[k] for k in names], axis=1)


def pool(d, tagfilter=None):
    """d = dict from collect.load; returns {tag: Point}"""
    g = collections.OrderedDict()
    order = np.argsort(d["idx"], kind="stable")
    rec, idx = d["rec"][order], d["idx"][order]
    starts = np.searchsorted(idx, np.arange(len(d["hdr"]) + 1))
    for i, h in enumerate(d["hdr"]):
        if tagfilter and not tagfilter(h["tag"]):
            continue
        g.setdefault(h["tag"], ([], []))
        g[h["tag"]][0].append((h, i))
        g[h["tag"]][1].append(rec[starts[i]:starts[i + 1]])
    return collections.OrderedDict((k, Point(k, a, b)) for k, (a, b) in g.items())


def merge(ds):
    hdr, rec, idx = [], [], []
    for d in ds:
        idx.append(d["idx"] + len(hdr))
        hdr += d["hdr"]
        rec.append(d["rec"])
    return dict(hdr=hdr, rec=np.concatenate(rec), idx=np.concatenate(idx), bad=0)
