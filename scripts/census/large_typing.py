"""Leading-order typing of large-rank components (infinite families in the ranks).

In units where every node has budget 2Y (+ const), with Y = N (SU(N)), 2n (USp(2n)), N-2 (SO(N)),
an edge i - j costs B_ij * Y_j (+ const) at i, with
    B_ij = 2  if (i USp, j SU or USp)  or  (i SO, j SU),   B_ij = 1 otherwise
(SU-SU, SO-USp half, USp-SO half, SU-USp, SU-SO full; SO-SO does not occur).  So the leading
order of the balance is C Y >= 0 for the generalized Cartan matrix C = 2 - B, and a typed graph
carries arbitrarily large labels iff C is of finite type (labels in a full cone) or affine type
(labels on a ray, plus bounded corrections) [Vinberg/Kac].  This script lists the typed trees with
<= NMAX nodes whose C is finite or affine, and checks each against the exact node equations with
labels >= LMIN by an integer program (exact budgets, fillable residuals by fundamentals/vectors).

Usage: python3 large_typing.py NMAX [LMIN]
"""
import sys, itertools
import numpy as np
import networkx as nx
from scipy.optimize import milp, LinearConstraint, Bounds

T_SU, T_SO, T_USp = 'SU', 'SO', 'USp'


def Bw(ti, tj):
    if ti == T_SO and tj == T_SO: return None
    if ti == T_USp and tj in (T_SU, T_USp): return 2
    if ti == T_SO and tj == T_SU: return 2
    return 1


def cartan(n, edges, typ):
    C = 2 * np.eye(n)
    for a, b in edges:
        x, y = Bw(typ[a], typ[b]), Bw(typ[b], typ[a])
        if x is None: return None
        C[a, b] -= x; C[b, a] -= y
    return C


def gcm_type(C):
    """'finite' / 'affine' / 'indefinite' for an indecomposable GCM (symmetrizable here: trees)."""
    n = len(C)
    # symmetrize: D C symmetric with D diagonal > 0 (tree => always possible)
    d = np.ones(n)
    G = nx.Graph(); G.add_nodes_from(range(n))
    for i in range(n):
        for j in range(n):
            if i != j and C[i, j] != 0: G.add_edge(i, j)
    for u, v in nx.bfs_edges(G, 0):
        # d_u C_uv = d_v C_vu
        d[v] = d[u] * C[u, v] / C[v, u]
    S = np.diag(d) @ C
    ev = np.linalg.eigvalsh((S + S.T) / 2)
    if ev.min() > 1e-9: return 'finite'
    if abs(ev.min()) < 1e-9 and (n == 1 or ev[1] > 1e-9): return 'affine'
    return 'indefinite'


def kac_name(n, edges, typ, kind):
    """a readable name: shape + number of double bonds"""
    db = sum(1 for a, b in edges if Bw(typ[a], typ[b]) != Bw(typ[b], typ[a]) or Bw(typ[a], typ[b]) == 2)
    return '%s/%d-double' % (kind, db)


def exact_large(n, edges, typ, LMIN):
    """integer program: ranks with Y >= LMIN, exact budgets, residual filled by fundamentals
    (SU: 2 per fund, USp: 1 per half-fund, SO: 4 per vector).  Variables: Y_i, f_i."""
    nv = 2 * n
    rows = []; lo = []; hi = []
    adj = [[] for _ in range(n)]
    for a, b in edges: adj[a].append(b); adj[b].append(a)
    for i in range(n):
        r = np.zeros(nv)
        # cost at i of the edge to j, in exact units, as affine function of Y_j:
        const = 0.0
        ti = typ[i]
        for j in adj[i]:
            tj = typ[j]
            if ti == T_SU:
                if tj == T_SU: r[j] += 2                 # 2 M
                elif tj == T_USp: r[j] += 2              # 2 * 2m = 2 Y
                elif tj == T_SO: r[j] += 2; const += 4   # 2 N = 2 (Y+2)
            elif ti == T_USp:
                if tj == T_SO: r[j] += 1; const += 2     # N = Y+2
                elif tj in (T_SU, T_USp): r[j] += 2      # 2 m resp. 4m = 2 Y
            elif ti == T_SO:
                if tj == T_USp: r[j] += 2                # 4 m = 2 Y
                elif tj == T_SU: r[j] += 4               # 4 m = 4 Y
        # budget: SU 4Y, USp 2Y + 4, SO 4Y
        bud_c = 4 if ti == T_SU else (2 if ti == T_USp else 4)
        bud_k = 0 if ti != T_USp else 4
        unit = 2 if ti == T_SU else (1 if ti == T_USp else 4)
        r[i] -= bud_c
        r[n + i] += unit
        rows.append(r); lo.append(bud_k - const); hi.append(bud_k - const)
    # USp labels even: Y_i = 2 z_i  (extra variables z, rows Y_i - 2 z_i = 0)
    usp = [i for i in range(n) if typ[i] == T_USp]
    nz = len(usp)
    rows = [np.concatenate([r, np.zeros(nz)]) for r in rows]
    for k, i in enumerate(usp):
        r = np.zeros(nv + nz); r[i] = 1; r[nv + k] = -2
        rows.append(r); lo.append(0); hi.append(0)
    c = np.zeros(nv + nz); c[:n] = 1
    lb = np.zeros(nv + nz); lb[:n] = LMIN
    res = milp(c, constraints=LinearConstraint(np.array(rows), lo, hi), integrality=np.ones(nv + nz),
               bounds=Bounds(lb, np.full(nv + nz, 10 ** 6)))
    if res.status != 0: return None
    return [int(round(x)) for x in res.x[:n]]


def run(NMAX, LMIN):
    out = []
    for n in range(1, NMAX + 1):
        for T in nx.nonisomorphic_trees(n) if n > 1 else [nx.empty_graph(1)]:
            edges = list(T.edges())
            seen = set()
            for typ in itertools.product((T_SU, T_SO, T_USp), repeat=n):
                C = cartan(n, edges, typ)
                if C is None: continue
                # canonical up to automorphism
                key = min(tuple(typ[p[i]] for i in range(n))
                          for p in (list(m.values()) for m in nx.algorithms.isomorphism.GraphMatcher(T, T).isomorphisms_iter()))
                if key in seen: continue
                seen.add(key)
                g = gcm_type(C)
                if g == 'indefinite': continue
                Y = exact_large(n, edges, typ, LMIN)
                out.append((n, edges, typ, g, Y))
    return out


if __name__ == '__main__':
    NMAX = int(sys.argv[1]); LMIN = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    res = run(NMAX, LMIN)
    for n, edges, typ, g, Y in res:
        print(n, g, 'large' if Y else 'NO-large', edges, typ, Y)
    if len(sys.argv) > 3:
        import json
        json.dump([{'n': n, 'edges': edges, 'typing': typ, 'cartan_type': g,
                    'large_labels_exist': Y is not None, 'example_labels': Y}
                   for n, edges, typ, g, Y in res], open(sys.argv[3], 'w'), indent=1)
