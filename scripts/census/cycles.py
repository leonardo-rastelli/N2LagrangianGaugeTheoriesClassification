"""Census engine, part 4: components whose 2-gon graph has a cycle (affine A~).

Cycles carry no allowance in the clean balance (Quiver/Clean.lean: emb_df_zero), so an
embedded cycle is the whole component, exactly balanced, with constant clean label c.
(1) cycles of length >= 3: closed walks in the transfer graph of trunk vertex types at label c;
(2) length 2 (double edges): two parallel hypers, or one full hyper in a pseudoreal pair.

Usage: python3 cycles.py Cmax
"""
import sys, itertools
from core import all_kinds, edge_options, budget, fillable, label, kname, fill_table
from plateau import trunk_types, kinds_with_label


def transfer(c, kinds):
    T = trunk_types(c, kinds)
    # oriented vertex types: (k, inside-left side, inside-right side, residual)
    V = []
    for k, h1, h2, r in T:
        V.append((k, h1, h2, r))
        if h1 != h2: V.append((k, h2, h1, r))
    arcs = {i: [] for i in range(len(V))}
    for i, (k, hl, hr, r) in enumerate(V):
        _, kn, eo = hr
        for j, (k2, hl2, hr2, r2) in enumerate(V):
            if k2 != kn: continue
            _, kb, eo2 = hl2
            if kb == k and eo2[0] == eo[1] and eo2[1] == eo[0] and eo2[2] == eo[2]:
                arcs[i].append(j)
    return V, arcs


def sccs(n, arcs):
    idx = {}; low = {}; st = []; on = set(); out = []; c = [0]
    def strong(v):
        idx[v] = low[v] = c[0]; c[0] += 1; st.append(v); on.add(v)
        for w in arcs[v]:
            if w not in idx: strong(w); low[v] = min(low[v], low[w])
            elif w in on: low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            comp = []
            while True:
                w = st.pop(); on.discard(w); comp.append(w)
                if w == v: break
            out.append(comp)
    for v in range(n):
        if v not in idx: strong(v)
    return out


def cycles_upto(V, arcs, L):
    """closed walks of length <= L up to rotation/reflection (as vertex-type words)"""
    seen = set(); out = []
    def canon(word):
        n = len(word); best = None
        for w in (word, [rev(x) for x in reversed(word)]):
            for s in range(n):
                t = tuple(w[s:] + w[:s])
                if best is None or t < best: best = t
        return best
    def rev(i):
        k, hl, hr, r = V[i]
        for j, (k2, hl2, hr2, r2) in enumerate(V):
            if k2 == k and hl2 == hr and hr2 == hl: return j
        raise ValueError
    def dfs(path):
        if len(path) > L: return
        for w in arcs[path[-1]]:
            if w == path[0] and len(path) >= 3:
                cw = canon(path)
                if cw not in seen: seen.add(cw); out.append(list(path))
            if len(path) < L: dfs(path + [w])
    for v in range(len(V)): dfs([v])
    return out


def double_edges(Cmax):
    """two-node components with edgeW >= 2: parallel w=1 hypers or one w=2 hyper"""
    ks = all_kinds(Cmax)
    out = []
    for a, b in itertools.combinations_with_replacement(ks, 2):
        opts = [e for e in edge_options(a, b) if e[3] <= budget(a) and e[4] <= budget(b)]
        for r in (1, 2, 3, 4):
            for combo in itertools.combinations_with_replacement(opts, r):
                w = sum(e[5] for e in combo)
                if w < 2: continue
                ca = sum(e[3] for e in combo); cb = sum(e[4] for e in combo)
                if ca > budget(a) or cb > budget(b): continue
                if budget(a) - ca in fillable(a) and budget(b) - cb in fillable(b):
                    out.append((a, b, combo, budget(a) - ca, budget(b) - cb))
    return out


if __name__ == '__main__':
    Cmax = int(sys.argv[1])
    kinds = all_kinds(Cmax)
    for c in range(1, Cmax + 1):
        V, arcs = transfer(c, kinds)
        comps = [s for s in sccs(len(V), arcs) if len(s) > 1 or s[0] in arcs[s[0]]]
        if not V: continue
        cyc = cycles_upto(V, arcs, 4)
        print('c', c, 'vertex types', len(V), 'cyclic SCCs', len(comps),
              'cycles(len<=4)', len(cyc))
        for comp in comps:
            print('   SCC', sorted({kname(V[i][0]) + ('+%d' % V[i][3] if V[i][3] else '') for i in comp}))
        if c <= 8:
            for w in cyc:
                print('     ', ' - '.join(kname(V[i][0]) + ('+%d' % V[i][3] if V[i][3] else '') +
                                       '(%s|%s)' % (V[i][1][2][0], V[i][2][2][0]) for i in w))
    print('double edges (labels <=', Cmax, '):')
    for a, b, combo, ra, rb in double_edges(Cmax):
        print('  ', kname(a), kname(b), [e[:3] for e in combo], ra, rb)
