"""Run the no-plateau census for root labels 1..Mmax and pickle the non-Dynkin, non-affine trees
plus per-M counts of Dynkin/affine groups.  Usage: python3 run_sporadic.py Mmax out.pkl"""
import sys, pickle, time
from gen import Gen, roots, items_fixed, tree_to_graph, canon
Mmax = int(sys.argv[1]); out = sys.argv[2]
M0 = int(sys.argv[3]) if len(sys.argv) > 3 else 1
G = Gen(Mmax); found = {}; stats = []; t0 = time.time()
for M in range(M0, Mmax + 1):
    G.memo = {k: v for k, v in G.memo.items() if k[3] is not None}
    G.items_memo = {k: v for k, v in G.items_memo.items() if k[0][3] is not None}
    rs = roots(G, M)
    nX = 0; aff = {}; ndyn = 0
    for st, key in rs:
        y, sk = key
        if sk == 'X':
            for t in items_fixed(G, st, key):
                nodes, edges = tree_to_graph(t)
                c = canon(nodes, edges)
                if c not in found:
                    found[c] = (M, nodes, edges); nX += 1
        elif sk.startswith('AFF:'):
            aff[sk[4:]] = aff.get(sk[4:], 0) + G.count(st, key)
        else:
            ndyn += G.count(st, key)
    stats.append({'M': M, 'X': nX, 'affine_rooted': aff, 'dynkin_rooted': ndyn,
                  'states': G.nstates, 't': round(time.time() - t0, 1)})
    print(stats[-1], flush=True)
    pickle.dump((found, stats), open(out, 'wb'))
