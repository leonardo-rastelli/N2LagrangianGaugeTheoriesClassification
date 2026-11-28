"""Census engine, part 3: plateaus (trunks).

A plateau vertex has two distinct neighbours of its own clean label c; by the clean balance it
has no other neighbour, and by weak concavity c is the maximal label.  The label-c vertices form
a path (trunk) v_0 - v_1 - ... - v_L - v_{L+1} (L >= 1 interior vertices, all of degree 2) or a
cycle (affine A~, treated elsewhere).  The two *end vertices* v_0, v_{L+1} carry rooted subtrees
with labels < c ('ends'), enumerated with gen.Gen.

For every c: the trunk transfer graph (interior vertex types: kind, left edge, right edge,
fillable residual), and the ends hanging at each (trunk kind, edge, end kind), classified as
A (a path), D (a path ending in a fork of two leaves) or X (exotic: the theory is non-Dynkin
for every trunk length).  Families = (end, trunk word, end).

Usage: python3 plateau.py C1 C2 [v | out.json]
"""
import sys, itertools, pickle
from core import all_kinds, edge_options, budget, fillable, label, min_label, kname
from gen import Gen, items_fixed, tree_to_graph, show, parse

LABELS_CACHE = {}


def kinds_with_label(c, kinds):
    out = []
    for k in kinds:
        t, N = k
        if t == 'A' and N == 2: ok = c in (1, 2)
        elif k == ('C', 4): ok = c in (3, 4)
        elif t == 'G': ok = c == 4
        elif t == 'O': ok = N - 2 == c
        else: ok = N == c
        if ok: out.append(k)
    return out


def trunk_types(c, kinds):
    """interior trunk vertices: (k, (kL, iL_at_k, iL_at_kL, costL), (kR, ...)) with label c"""
    ks = kinds_with_label(c, kinds)
    half_edges = []   # (k, kn, eo) with eo seen from k
    for k in ks:
        for kn in ks:
            for eo in edge_options(k, kn):
                if eo[5] == 1 and eo[3] <= budget(k) and eo[4] <= budget(kn):
                    half_edges.append((k, kn, eo))
    types = []
    for k in ks:
        hs = [h for h in half_edges if h[0] == k]
        for h1, h2 in itertools.combinations_with_replacement(hs, 2):
            cost = h1[2][3] + h2[2][3]
            if cost > budget(k) or budget(k) - cost not in fillable(k): continue
            used = [(h1[2][0], h1[1], h1[2][1]), (h2[2][0], h2[1], h2[2][1])]
            if label(k, used) != c: continue
            types.append((k, h1, h2, budget(k) - cost))
    return types


def end_shape(key):
    """A / D / X for the rooted shape at the end vertex (trunk attached at the root)."""
    if key == 'X': return 'X'
    adj = parse(key)
    v, p = 0, None
    while True:
        ch = [u for u in adj[v] if u != p]
        if len(ch) == 0: return 'A'
        if len(ch) == 1: p, v = v, ch[0]; continue
        if len(ch) == 2 and all(len(adj[u]) == 1 for u in ch): return 'D'
        return 'X'


def analyse(c, G, verbose=False):
    kinds = G.kinds
    T = trunk_types(c, kinds)
    # neighbour relation: a trunk vertex t = (k, h1, h2) offers two sides; each side
    # (k, kn, eo) must be matched by a vertex of kind kn whose side is (kn, k, eo reversed)
    sides = set()
    for k, h1, h2, r in T:
        sides.add(h1); sides.add(h2)
    # ends: for each side (kt, ke, eo) of a trunk vertex, the end vertex ke with parent kt
    G.root_label = None
    ends = {}
    for kt, ke, eo in sorted(sides, key=repr):
        st = (ke, eo[4], (eo[1], kt, eo[0]), c, True)
        r = G.node(*st)
        grp = {'A': 0, 'D': 0, 'X': 0}; X = []
        for (y, key), alts in (r or {}).items():
            if y != c: continue
            n = G.count(st, (y, key))
            s = end_shape(key)
            grp[s] += n
            if s == 'X':
                for t in items_fixed(G, st, (y, key)):
                    X.append(t)
        ends[(kt, ke, eo)] = (grp, X)
    return T, ends


def describe_end(kt, t):
    nodes, edges = tree_to_graph(t)
    return show(nodes, edges)


if __name__ == '__main__':
    C1, C2 = int(sys.argv[1]), int(sys.argv[2])
    G = Gen(C2)
    allres = {}
    for c in range(C1, C2 + 1):
        T, ends = analyse(c, G)
        nX = sum(len(v[1]) for v in ends.values())
        print('c', c, 'trunk types', len(T), 'sides', len(ends), 'exotic ends', nX, flush=True)
        if len(sys.argv) > 3 and sys.argv[3] == 'v':
            for k, h1, h2, r in T:
                print('   trunk', kname(h1[1]), '-', kname(k) + ('+%d' % r if r else ''), '-', kname(h2[1]),
                      h1[2][:2], h2[2][:2])
            for (kt, ke, eo), (grp, X) in ends.items():
                print('   end at', kname(kt), '->', kname(ke), eo[:2], grp)
                for t in X: print('       X', describe_end(kt, t))
        allres[c] = (T, {k: (g, [tree_to_graph(t) for t in X]) for k, (g, X) in ends.items()})
    pickle.dump(allres, open('/tmp/plateau_%d_%d.pkl' % (C1, C2), 'wb'))
    if len(sys.argv) > 3 and sys.argv[3].endswith('.json'):
        import json
        out = {}
        for c, (T, ends) in allres.items():
            out[c] = {'trunk_vertex_types': [[kname(h1[1]), kname(k), kname(h2[1]), r] for k, h1, h2, r in T],
                      'ends': [{'trunk_vertex': kname(kt), 'end_vertex': kname(ke), 'edge_irreps': list(eo[:2]),
                                'half': eo[2] == 1, 'counts': g, 'exotic': [show(*x) for x in X]}
                               for (kt, ke, eo), (g, X) in ends.items()],
                      'exotic_ends_total': sum(len(X) for g, X in ends.values())}
        json.dump(out, open(sys.argv[3], 'w'), indent=1)
