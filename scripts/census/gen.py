"""Census engine, part 2: labelled trees grown from a vertex of maximal clean label.

Every connected conformal content whose 2-gon graph is a tree satisfies the clean balance
(Semisimple/FinalClean.lean: clean_bal), hence weak concavity (Quiver/Clean.lean: wconc'):
for distinct neighbours x, x' of z, Y_z <= Y_x' => Y_x <= Y_z.  Rooted at a vertex of maximal
label, labels are therefore non-increasing away from the root.  A *plateau* is a vertex with two
distinct neighbours of its own label; without a plateau every vertex has at most one neighbour
of equal label, so labels drop strictly every two steps (depth <= 2M).

`Gen(M)` enumerates all such trees with root label M and no plateau, exactly conformal at every
node (local matter fills the residual budget exactly), grouped lazily by rooted *shape*, so that
the (many) Dynkin-shaped subtrees are counted but never listed.  Shapes are classified at the
root: finite ADE, affine ADE, or X (neither).

Usage:  python3 gen.py M1 M2      # census of no-plateau trees with root label in [M1, M2]
"""
import sys, itertools, json, time
from functools import lru_cache
from math import comb
from core import (budget, edge_options, all_kinds, min_label, label, fillable, kname,
                  roles)

sys.setrecursionlimit(100000)


# ---------------------------------------------------------------- shapes
def parse(s):
    """rooted canonical string '(' children ')' -> adjacency"""
    adj = [[]]; st = []; cur = None
    for ch in s:
        if ch == '(':
            if cur is None: cur = 0
            else:
                adj.append([]); v = len(adj) - 1
                adj[cur].append(v); adj[v].append(cur); st.append(cur); cur = v
        else:
            cur = st.pop() if st else None
    return adj


@lru_cache(None)
def classify_adj(adj_t):
    adj = [list(x) for x in adj_t]
    n = len(adj)
    deg = [len(a) for a in adj]
    if n == 0: return 'empty'
    if max(deg) >= 5: return 'X'
    if max(deg) == 4:
        return 'Dt4' if n == 5 else 'X'
    br = [v for v in range(n) if deg[v] == 3]
    if not br: return 'A%d' % n
    if len(br) > 2: return 'X'
    def arms(c):
        out = []
        for u in adj[c]:
            L = 1; p, x = c, u
            while deg[x] == 2:
                nx = adj[x][0] if adj[x][0] != p else adj[x][1]
                p, x = x, nx; L += 1
            out.append((L, deg[x]))
        return out
    if len(br) == 2:
        # D~: both branch points have two leaf arms of length 1
        a1, a2 = arms(br[0]), arms(br[1])
        if sorted(l for l, d in a1 if d == 1) == [1, 1] and sorted(l for l, d in a2 if d == 1) == [1, 1]:
            return 'Dt%d' % (n - 1)
        return 'X'
    p, q, r = sorted(l for l, _ in arms(br[0]))
    if p == 1 and q == 1: return 'D%d' % n
    if (p, q, r) == (1, 2, 2): return 'E6'
    if (p, q, r) == (1, 2, 3): return 'E7'
    if (p, q, r) == (1, 2, 4): return 'E8'
    if (p, q, r) == (2, 2, 2): return 'Et6'
    if (p, q, r) == (1, 3, 3): return 'Et7'
    if (p, q, r) == (1, 2, 5): return 'Et8'
    return 'X'


def classify(s):
    adj = parse(s)
    return classify_adj(tuple(tuple(a) for a in adj))


def is_dynkin_class(c):
    return c[0] in 'ADE' and not c.startswith('Dt') and not c.startswith('Et')


@lru_cache(None)
def node_key(child_keys):
    if any(k == 'X' for k in child_keys): return 'X'
    s = '(' + ''.join(sorted(child_keys)) + ')'
    c = classify(s)
    return s if is_dynkin_class(c) else 'X'


# ---------------------------------------------------------------- generator
class Gen:
    def __init__(s, Ymax):
        s.Ymax = Ymax
        s.kinds = all_kinds(Ymax)
        s.memo = {}
        s.cnt_memo = {}
        s.items_memo = {}
        s.nstates = 0

    def child_cands(s, k, R, ymax):
        """(eo, kc) with tree edge (w = 1), cost at k <= R, cost at kc <= budget(kc),
        min_label(kc) <= ymax."""
        out = []
        for kc in s.kinds:
            if min_label(kc) > ymax: continue
            for eo in edge_options(k, kc):
                if eo[5] != 1 or eo[3] > R or eo[4] > budget(kc): continue
                out.append((eo, kc))
        return out

    def node(s, k, pc, used_parent, yp, allow_eq):
        """groups of subtrees for a node of kind k whose parent edge costs pc at k.
        yp = parent label (None at the root: then the root label is s.root_label).
        Returns dict (y, key) -> number of labelled subtrees (memoised; the subtrees themselves
        are re-enumerated on demand by `items_fixed`)."""
        st = (k, pc, used_parent, yp, allow_eq)
        if st in s.memo: return s.memo[st]
        s.memo[st] = None
        s.nstates += 1
        res = {}
        for y, rem, ch, key in s.enum(st):
            p = 1
            for (cst, ckey), m in _groups(ch):
                p *= comb(s.memo[cst][ckey] + m - 1, m)
            res[(y, key)] = res.get((y, key), 0) + p
        s.memo[st] = res
        return res

    def enum(s, st):
        """all alternatives (y, residual, children, key) of state st; children = tuple of
        (child_state, child_key) with repetitions."""
        k, pc, used_parent, yp, allow_eq = st
        R = budget(k) - pc
        fil = fillable(k)
        if yp is None:
            ys = [s.root_label]
        else:
            ys = sorted({label(k, []), label(k, [('F', None, None)]), min_label(k)})
            ys = [y for y in ys if y <= yp and (allow_eq or y < yp) and y <= s.Ymax]
        for y in ys:
            if yp is None and min_label(k) > y: continue
            cands = s.child_cands(k, R, y)
            cstates = []
            for eo, kc in cands:
                ceq = (yp is None) or (y != yp)
                cst = (kc, eo[4], (eo[1], k, eo[0]), y, ceq)
                r = s.node(*cst)
                if r: cstates.append((eo[3], cst, sorted(r.keys())))
            def rec(i, rem, acc):
                if i == len(cstates):
                    if rem in fil: yield list(acc), rem
                    return
                cost, cst, keys = cstates[i]
                yield from rec(i + 1, rem, acc)
                m = 1
                while m * cost <= rem:
                    yield from rec(i + 1, rem - m * cost, acc + [(cst, keys, m)])
                    m += 1
            for chosen, rem in rec(0, R, []):
                used = ([used_parent] if used_parent else []) + \
                       [(cst[2][2], cst[0], cst[2][0]) for cst, _, m in chosen for _ in range(m)]
                if label(k, used) != y: continue
                per = []
                for cst, keys, m in chosen:
                    per.append([(cst, combo) for combo in itertools.combinations_with_replacement(keys, m)])
                for pick in itertools.product(*per):
                    ch = []
                    neq = 0
                    for cst, combo in pick:
                        for (yc, kk) in combo:
                            ch.append((cst, (yc, kk)))
                            if yc == y: neq += 1
                    if neq > (1 if ((yp is None) or y != yp) else 0): continue
                    kks = tuple(kk for _, (yc, kk) in ch)
                    key = node_key(kks)
                    if yp is None and key == 'X' and 'X' not in kks:
                        c = classify('(' + ''.join(sorted(kks)) + ')')
                        if not is_dynkin_class(c): key = 'AFF:' + c if c != 'X' else 'X'
                    yield y, rem, tuple(ch), key

    def count(s, st, key):
        return s.memo[st][key]


def _groups(ch):
    g = {}
    for c in ch: g[c] = g.get(c, 0) + 1
    return list(g.items())


def items_fixed(G, st, key):
    """materialise all trees of group (st, key) (re-enumerating the alternatives)."""
    ck = (st, key)
    if ck in G.items_memo: return G.items_memo[ck]
    out = []
    k = st[0]
    if st[3] is None: G.root_label = key[0]
    for y, rem, ch, kk in G.enum(st):
        if (y, kk) != key: continue
        per = []
        for (cst, ckey), m in _groups(ch):
            sub = items_fixed(G, cst, ckey)
            per.append([[sub[i] for i in c] for c in itertools.combinations_with_replacement(range(len(sub)), m)])
        for pick in itertools.product(*per):
            kids = [t for grp in pick for t in grp]
            edge = None if st[2] is None else {'here': st[2][0], 'there': st[2][2]}
            out.append({'k': k, 'y': y, 'res': rem, 'edge': edge, 'ch': kids})
    G.items_memo[ck] = out
    return out


def roots(G, M):
    """all (state, key) at root label M"""
    G.root_label = M
    out = []
    for k in G.kinds:
        if min_label(k) > M: continue
        # root label must be M
        st = (k, 0, None, None, True)
        G.memo.pop(st, None)
        r = G.node(*st)
        for (y, key) in r:
            out.append((st, (y, key)))
    return out


# ---------------------------------------------------------------- canonical form
def tree_to_graph(t):
    nodes = []; edges = []
    def go(t, par):
        i = len(nodes); nodes.append((t['k'], t['y'], t['res']))
        if par is not None: edges.append((par, i, t['edge']['there'], t['edge']['here']))
        for c in t['ch']: go(c, i)
    go(t, None)
    return nodes, edges


def canon(nodes, edges):
    adj = [[] for _ in nodes]
    for a, b, ia, ib in edges:
        adj[a].append((b, ia, ib)); adj[b].append((a, ib, ia))
    M = max(n[1] for n in nodes)
    def enc(v, p):
        k, y, r = nodes[v]
        sub = sorted('%s>%s' % (iv, enc(u, v)) + '<' + iu for u, iv, iu in adj[v] if u != p
                     for _ in [0])
        return '[%s%d:%d|%s]' % (k[0], k[1], r, ','.join(sub))
    return min(enc(v, None) for v in range(len(nodes)) if nodes[v][1] == M)


def shape_class(nodes, edges):
    adj = [[] for _ in nodes]
    for a, b, *_ in edges: adj[a].append(b); adj[b].append(a)
    return classify_adj(tuple(tuple(x) for x in adj))


def show(nodes, edges):
    adj = [[] for _ in nodes]
    for a, b, ia, ib in edges:
        adj[a].append((b, ia, ib)); adj[b].append((a, ib, ia))
    M = max(n[1] for n in nodes)
    r0 = next(v for v in range(len(nodes)) if nodes[v][1] == M)
    def go(v, p, via):
        k, y, r = nodes[v]
        s = kname(k) + (('{%s}' % via) if via and via not in ('F', 'V') else '')
        if r: s += '+%d' % r
        kids = [go(u, v, iu) for u, iv, iu in adj[v] if u != p]
        tag = [iv for u, iv, iu in adj[v] if u != p]
        if kids:
            s += '[' + ','.join(sorted(kids)) + ']'
        return s
    return go(r0, None, None)


def run(M1, M2, verbose=False, timeout=None):
    t0 = time.time()
    G = Gen(M2)
    found = {}
    stats = []
    for M in range(M1, M2 + 1):
        G.memo = {k: v for k, v in G.memo.items() if k[3] is not None}  # keep non-root states
        rs = roots(G, M)
        nX = 0; nAff = 0
        for st, key in rs:
            if key[1] == 'X':
                for t in items_fixed(G, st, key):
                    nodes, edges = tree_to_graph(t)
                    c = canon(nodes, edges)
                    if c not in found:
                        found[c] = (M, nodes, edges); nX += 1
        stats.append((M, nX, G.nstates, round(time.time() - t0, 1)))
        print('M', M, 'X-trees', nX, 'states', G.nstates, 't', round(time.time() - t0, 1), flush=True)
        if timeout and time.time() - t0 > timeout:
            print('timeout'); break
    return G, found, stats


if __name__ == '__main__':
    M1, M2 = int(sys.argv[1]), int(sys.argv[2])
    G, found, stats = run(M1, M2)
    for c, (M, nodes, edges) in sorted(found.items(), key=lambda x: (x[1][0], len(x[1][1]))):
        if len(sys.argv) > 3: print(M, len(nodes), show(nodes, edges))
