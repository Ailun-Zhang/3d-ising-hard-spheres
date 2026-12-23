"""Checks the formal proofs: build, axioms, list of theorems.

    python lean/verify.py              with Lake (Elan installed): fetches the Mathlib cache, builds, audits
    python lean/verify.py --direct     without Lake: `lean` 4.36.0 on the PATH (or LEAN=...) and LEAN_PATH pointing to a compiled Mathlib of the
                                       revision in lakefile.toml.  LEAN_OPTIONS="-j 2 -M 8192" limits threads and memory (MB).
                                       Only files that have changed since the last call are compiled

Everything is written to build/lean (direct) or lean/.lake (Lake).  Permitted axioms: propext, Classical.choice, Quot.sound.
"""
import csv
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def run(command, **k):
    r = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, **k)
    text = r.stdout.decode('utf-8', errors='replace')
    if r.returncode or re.search(r'error:|declaration uses .sorry', text):
        sys.exit('%s failed\n%s' % (' '.join(map(str, command)), text[-3000:]))
    return text


def with_lake():
    run(['lake', 'exe', 'cache', 'get'])
    run(['lake', 'build'])
    return run(['lake', 'env', 'lean', 'Audit.lean'])


def direct():
    lean, out = [os.environ.get('LEAN', 'lean'), *os.environ.get('LEAN_OPTIONS', '').split()], ROOT.parent / 'build' / 'lean'
    (out / 'CriticalDroplets').mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), os.environ.get('LEAN_PATH', '')]))
    done, waiting = set(), {p.stem: p for p in (ROOT / 'CriticalDroplets').glob('*.lean')}
    result = lambda n: out / 'CriticalDroplets' / (n + '.olean')
    needs = {n: set(re.findall(r'^import CriticalDroplets\.(\w+)', p.read_text(encoding='utf-8'), re.M)) for n, p in waiting.items()}
    while waiting:
        n = next(k for k in sorted(waiting) if needs[k] <= done)
        target, source = result(n), waiting.pop(n)
        if not target.exists() or target.stat().st_mtime < max(q.stat().st_mtime for q in (source, *map(result, needs[n]))):        # not compiled yet, or it or an imported file has changed
            run([*lean, '-o', str(target), 'CriticalDroplets/%s.lean' % n], env=env)
            print('compiled CriticalDroplets/%s.lean' % n, flush=True)
        done.add(n)
    run([*lean, '-o', str(out / 'CriticalDroplets.olean'), 'CriticalDroplets.lean'], env=env)
    return run([*lean, 'Audit.lean'], env=env)


if __name__ == '__main__':
    audit = direct() if '--direct' in sys.argv else with_lake()
    axioms = {n: set(a.replace('\n', ' ').replace(' ', '').split(',')) for n, a in re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", audit)}
    axioms.update({n: set() for n in re.findall(r"'([\w.]+)' does not depend on any axioms", audit)})
    listed = list(csv.DictReader(open(ROOT / 'THEOREMS.csv', encoding='utf-8')))
    for r in listed:
        source, parts = (ROOT / r['file']).read_text(encoding='utf-8'), r['theorem'].split('.')                                # the name as declared, with or without an inner namespace
        if r['theorem'] not in axioms or not re.search(r'^(theorem|lemma) (%s|%s)\b' % (re.escape('.'.join(parts[1:])), re.escape(parts[-1])), source, re.M):
            sys.exit('%s: not found or not audited' % r['theorem'])
    extra = {n: a - ALLOWED for n, a in axioms.items() if a - ALLOWED}
    if extra:
        sys.exit('unexpected axioms: %s' % extra)
    print('%d theorems audited, axioms: %s; all %d entries of THEOREMS.csv found' % (len(axioms), ', '.join(sorted(set().union(*axioms.values()))), len(listed)))
