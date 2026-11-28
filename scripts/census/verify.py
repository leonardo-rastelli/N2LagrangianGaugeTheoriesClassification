"""Exact check of a content in the semisimple model with the root data of lie.py
(independent of the budget bookkeeping of core.py): b = 0 at every factor."""
from fractions import Fraction as F
from functools import lru_cache
from core import lie_type, edge_options, fill_table, local_units, SO4_EXTRA
import lie


@lru_cache(None)
def alg(k):
    return lie.Alg(*lie_type(k))


def irrep_weight(k, iid):
    g = alg(k); n = g.n
    z = [0] * n
    t, N = k
    if iid == 'F' or iid == 'V' or iid == '7':
        z[0] = 1
    elif iid == 'adj':
        assert k == ('A', 2); z[0] = 2
    elif iid == 'L2':
        if k == ('A', 4): z[1] = 1
        elif k == ('C', 4): z[1] = 1
        else: raise ValueError(k)
    elif iid == 'S':
        assert k == ('O', 7); z[2] = 1
    else:
        raise ValueError(iid)
    return tuple(z)


def edge_mul(ku, kv, iu, iv, w=1):
    for e in edge_options(ku, kv):
        if e[0] == iu and e[1] == iv and e[5] == w:
            return e[2]
    raise ValueError((ku, kv, iu, iv))


def content(nodes, edges, fills):
    """nodes: list of kinds; edges: (a, b, ia, ib, mul); fills: per node a tuple of
    multiplicities over local_units(k) (+ SO4_EXTRA at USp(4)).
    Returns factors (list of kinds) and hypers [(dict node->weight, half)]."""
    facs = [('A', 2) if k == ('O', 4) else k for k in nodes]
    hy = []
    for a, b, ia, ib, mul in edges:
        if ('O', 4) in (nodes[a], nodes[b]):
            so4, u = (a, b) if nodes[a] == ('O', 4) else (b, a)
            x = len(facs); facs.append(('A', 2))
            hy.append(({so4: (1,), x: (1,), u: (1, 0)}, True))
            continue
        ws = {a: irrep_weight(nodes[a], ia), b: irrep_weight(nodes[b], ib)}
        if mul == 1: hy.append((ws, True))
        else: hy.append((ws, False))
    for v, k in enumerate(nodes):
        us = list(local_units(k))
        f = fills[v]
        for i, u in enumerate(us):
            for _ in range(f[i]):
                hy.append(({v: tuple(u[0])}, u[3] == 'p'))
    return facs, hy


def conformal(facs, hy):
    algs = [alg(k) for k in facs]
    for x, g in enumerate(algs):
        tot = F(0)
        for ws, half in hy:
            if x not in ws: continue
            d = 1
            for y, w in ws.items():
                if y != x: d *= algs[y].dim(w)
            tot += (1 if half else 2) * g.idx(ws[x]) * d
        if tot != 2 * g.idx(g.adjw()):
            return False, (x, facs[x], tot, 2 * g.idx(g.adjw()))
    return True, None


def check_tree(nodes, edges, residuals):
    """nodes: kinds; edges (a, b, ia, ib) tree edges (w = 1); residuals per node.
    Checks the first fill of every node."""
    E = [(a, b, ia, ib, edge_mul(nodes[a], nodes[b], ia, ib)) for a, b, ia, ib in edges]
    fills = []
    for k, r in zip(nodes, residuals):
        ex = SO4_EXTRA if k == ('C', 4) else ()
        tab = fill_table(k, ex)
        assert tab[r], (k, r)
        fills.append(tab[r][0])
    facs, hy = content(nodes, E, fills)
    return conformal(facs, hy)
