"""Exact check (lie.py) of the SO(8)-USp(6) trunk families: for every unordered pair of ends with
at least one exotic end and trunk lengths L = 0..LMAX (interior plateau vertices), build the
skeleton, check b = 0 at every factor for every local fill, and record the shape class.
Usage: python3 trunk_check.py LMAX"""
import sys, itertools, collections
from gen import Gen, items_fixed, tree_to_graph, classify_adj
from plateau import analyse, end_shape
from expand import check_all

LMAX = int(sys.argv[1])
G = Gen(6)
T, ends = analyse(6, G)
E = {}
for (kt, ke, eo), (grp, X) in ends.items():
    if kt[0] == 'A' or ke[0] == 'A': continue
    st = (ke, eo[4], (eo[1], kt, eo[0]), 6, True)
    L = []
    for (y, key) in G.node(*st):
        if y != 6: continue
        for t in items_fixed(G, st, (y, key)):
            L.append((end_shape(key), tree_to_graph(t)))
    E[ke] = L
so8 = E[('O', 8)]; usp6 = E[('C', 6)]


def glue(ea, eb, L):
    """ea: SO(8)-end; eb: SO(8)- or USp(6)-end; L interior vertices alternating."""
    nodes = list(ea[0]); edges = list(ea[1])
    prev = 0  # root of ea is node 0 (SO(8))
    kind_prev = ('O', 8)
    for i in range(L):
        k = ('C', 6) if kind_prev == ('O', 8) else ('O', 8)
        nodes.append((k, 6, 0)); v = len(nodes) - 1
        edges.append((prev, v, 'V', 'F') if kind_prev == ('O', 8) else (prev, v, 'F', 'V'))
        prev, kind_prev = v, k
    off = len(nodes)
    nb, eb_ = eb
    nodes += list(nb)
    edges += [(a + off, b + off, ia, ib) for a, b, ia, ib in eb_]
    kb = nb[0][0]
    assert kb != kind_prev, 'parity'
    edges.append((prev, off, 'V', 'F') if kind_prev == ('O', 8) else (prev, off, 'F', 'V'))
    return nodes, edges


stat = collections.Counter(); bad = 0
pairs = []
for i, a in enumerate(so8):
    if a[0] != 'X': continue
    for j, b in enumerate(so8):
        if b[0] == 'X' and j < i: continue
        pairs.append((a, b))
    for b in usp6:
        pairs.append((a, b))
print('families', len(pairs))
for a, b in pairs:
    for L in range(0, LMAX + 1):
        kb = b[1][0][0][0]
        # parity: SO(8)-end ... SO(8)-end needs L odd; SO(8)-end ... USp(6)-end needs L even
        if (kb == ('O', 8)) != (L % 2 == 1): continue
        nodes, edges = glue(a[1], b[1], L)
        ok, info = check_all(nodes, edges)
        if not ok: bad += 1; print('BAD', L, info)
        adj = [[] for _ in nodes]
        for x, y, *_ in edges: adj[x].append(y); adj[y].append(x)
        c = classify_adj(tuple(tuple(z) for z in adj))
        stat[(L, c if c == 'X' else c.rstrip('0123456789'))] += 1
print('bad', bad)
for k in sorted(stat): print(k, stat[k])
