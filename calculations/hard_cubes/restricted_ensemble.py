"""Exact partition function of the metastable state on the square lattice: Ising model with all outer spins up, in which every cluster of reversed spins has at most four sites.

A configuration with n reversed spins and b bonds between them has 4n - 2b boundary bonds and the weight exp[-2K(4n - 2b) - 2hn].  In the variables

    tau = exp(-2h - 4K),        u = exp(-4K)

this is tau^n u^(n - b), and the weight of a square of side two is z_2 = tau^4.  The partition function is therefore a polynomial in tau and u with integer coefficients: the numbers of
configurations with given n and e = n - b.  A transfer matrix adds one site at a time.  Its state contains the clusters that touch the frontier and their sizes.  A polynomial
in u is stored as one integer whose digits are its coefficients.

    python calculations/hard_cubes/restricted_ensemble.py              5 s: tests against the enumeration of all configurations; the box of 6 x 6 sites against the stored result
    python calculations/hard_cubes/restricted_ensemble.py 8 10         computes boxes of 8 x 8 (10 s) and 10 x 10 sites (4 min) and compares them with
                                                          data/hard_cubes/restricted_partition_functions.json
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from critical_droplets.solver.inputs import DATA, output

STORED = DATA / 'hard_cubes' / 'restricted_partition_functions.json'
BITS = 112                                                                          # for one coefficient; enough for 10 x 10 sites


def digits(x):
    d = []
    while x:
        d.append(x & (1 << BITS) - 1)
        x >>= BITS
    return d or [0]


def restricted(width, height, largest=4):
    """list over n of the numbers of configurations with e = 0, 1, 2, ...; also the largest number of states"""
    states, vector, most = {((0,) * width, ()): 0}, np.array([[1]], dtype=object), 1    # state: name of the cluster at each of the last `width` sites (0: spin up), sizes
    for i in range(height):
        for j in range(width):
            new, moves = {}, {k: ([], []) for k in range(4)}                        # 0: spin up; 1, 2, 3: reversed spin with 0, 1, 2 reversed neighbors
            for (names, sizes), k in states.items():
                above, left = names[j], names[j - 1] if j else 0
                for reversed_spin in (False, True):
                    size = dict(enumerate(sizes, 1))
                    if reversed_spin:
                        joined = {x for x in (above, left) if x}
                        size[-1] = 1 + sum(sizes[x - 1] for x in joined)
                        if size[-1] > largest:
                            continue
                        line = [-1 if x in joined else x for x in names]
                        line[j], move = -1, 1 + (above > 0) + (left > 0)
                    else:
                        line, move = list(names), 0
                        line[j] = 0
                    order = {}                                                      # new names in the order of appearance
                    for x in line:
                        if x:
                            order.setdefault(x, len(order) + 1)
                    state = (tuple(order[x] if x else 0 for x in line), tuple(size[x] for x in order))
                    moves[move][0].append(k)
                    moves[move][1].append(new.setdefault(state, len(new)))
            result = np.zeros((len(new), vector.shape[1] + 1), dtype=object)
            for move, (source, target) in moves.items():
                if not source:
                    continue
                v = vector[np.array(source)]
                if move == 0:
                    np.add.at(result[:, :-1], np.array(target), v)
                else:                                                               # n grows by one, e = n - b by 1, 0, -1
                    v = v << BITS if move == 1 else v >> BITS if move == 3 else v
                    np.add.at(result[:, 1:], np.array(target), v)
            while result.shape[1] > 1 and not result[:, -1].any():
                result = result[:, :-1]
            states, vector, most = new, result, max(most, len(new))
    return [digits(int(x)) for x in vector.sum(axis=0)], most


def by_enumeration(width, height, largest):
    """the same numbers from all configurations"""
    n = width * height
    neighbors = [[k + d for d, inside in ((1, k % width < width - 1), (-1, k % width > 0), (width, k + width < n), (-width, k >= width)) if inside] for k in range(n)]
    count = {}
    for spins in range(1 << n):
        left, bonds, admitted = spins, 0, True
        while left and admitted:
            first = left & -left
            left ^= first
            todo, size = [first.bit_length() - 1], 0
            while todo:
                x = todo.pop()
                size += 1
                for y in neighbors[x]:
                    if spins >> y & 1:
                        bonds += 1
                        if left >> y & 1:
                            left ^= 1 << y
                            todo.append(y)
            admitted = size <= largest
        if admitted:
            key = (spins.bit_count(), spins.bit_count() - bonds // 2)
            count[key] = count.get(key, 0) + 1
    return count


def stored():
    with open(STORED, encoding='utf-8') as f:
        return {int(L): c for L, c in json.load(f).items()}


if __name__ == '__main__':
    for width, height, largest in ((4, 4, 4), (3, 5, 4), (5, 3, 3), (4, 4, 1)):
        counts, states = restricted(width, height, largest)
        found = {(n, e): v for n, row in enumerate(counts) for e, v in enumerate(row) if v}
        print('%d x %d sites, clusters of at most %d: %d states, all %d configurations: %s' % (width, height, largest, states, 1 << width * height,
                                                                                          'equal' if found == by_enumeration(width, height, largest) else 'DIFFERENT'))
    start, known, new = time.time(), stored(), {}
    for L in map(int, sys.argv[1:] or ['6']):
        new[L], states = restricted(L, L)
        print('%d x %d sites: %d states, degree %d in exp(-2h), %.0f s;  stored polynomial: %s' % (L, L, states, len(new[L]) - 1, time.time() - start, 'equal' if new[L] == known.get(L) else 'DIFFERENT'), flush=True)
    with open(output('hard_cubes/restricted_partition_functions.json'), 'w', encoding='utf-8', newline='\n') as f:
        json.dump(new, f)
