"""Independent brute force (no monotonicity assumption): all 2-gon trees with <= NMAX nodes
and node kinds of label <= L, exactly conformal; reports the non-Dynkin non-affine ones
without plateau, to cross-check gen.py.  Usage: python3 brute.py NMAX L"""
import sys
from core import all_kinds, edge_options, budget, fillable, label, min_label
from gen import classify_adj, is_dynkin_class, canon
NMAX, L = int(sys.argv[1]), int(sys.argv[2])
kinds = [k for k in all_kinds(L) if min_label(k) <= L]
seen = set(); results = {}
def key(nodes, edges, used):
    return canon([(k, 0, used[i]) for i, k in enumerate(nodes)], edges)
def finish(nodes, edges, used):
    res = [budget(k) - used[i] for i, k in enumerate(nodes)]
    if any(r not in fillable(k) for r, k in zip(res, nodes)): return
    us = [[] for _ in nodes]; adj = [[] for _ in nodes]
    for a, b, ia, ib in edges:
        us[a].append((ia, nodes[b], ib)); us[b].append((ib, nodes[a], ia))
        adj[a].append(b); adj[b].append(a)
    Y = [label(k, us[i]) for i, k in enumerate(nodes)]
    for v in range(len(nodes)):
        if sum(1 for u in adj[v] if Y[u] == Y[v]) >= 2: return   # plateau
    c = classify_adj(tuple(tuple(x) for x in adj))
    if is_dynkin_class(c) or c != 'X': return
    nd = [(k, Y[i], res[i]) for i, k in enumerate(nodes)]
    results[canon(nd, edges)] = (nd, edges)
def grow(nodes, edges, used):
    kk = key(nodes, edges, used)
    if kk in seen: return
    seen.add(kk)
    finish(nodes, edges, used)
    if len(nodes) == NMAX: return
    for v, kv in enumerate(nodes):
        R = budget(kv) - used[v]
        for kc in kinds:
            for e in edge_options(kv, kc):
                if e[5] != 1 or e[3] > R or e[4] > budget(kc): continue
                n2 = nodes + [kc]; u2 = used[:]; u2[v] += e[3]; u2.append(e[4])
                grow(n2, edges + [(v, len(nodes), e[0], e[1])], u2)
for k in kinds:
    grow([k], [], [0])
print('trees explored', len(seen), 'X no-plateau', len(results))
import pickle; pickle.dump(results, open('/tmp/brute_%d_%d.pkl' % (NMAX, L), 'wb'))
