"""Assemble the census: sporadic list, trunk families, cycles, large typings -> data/census/*.json
Usage: python3 analyse.py SPOR.pkl OUTDIR"""
import sys, json, pickle, itertools, collections
from core import kname, roles, fill_table, budget, local_units, unit_name
from gen import Gen, items_fixed, tree_to_graph, show, shape_class, canon
from plateau import analyse as plateau_analyse, end_shape, trunk_types
from expand import count_theories, check_all, theories, canon_theory, render, node_desc
from verify import edge_mul
from cycles import transfer, sccs, double_edges


def role_of(k, i):
    rs = [(r, d) for r, l, d, ii in roles(k) if ii == i]
    for r, d in rs:
        if r[0] in ('soV', 'uspF'): return r, d
    return rs[0] if rs else (None, None)


def sousp_reading(nodes, edges):
    """(type, reduced label) per node if every edge is an SO-vector x USp-fundamental
    half-hyper, else None"""
    rd = {}
    for a, b, ia, ib in edges:
        for v, i, w, j in ((a, ia, b, ib), (b, ib, a, ia)):
            r, d = role_of(nodes[v][0], i)
            if r is None: return None
            if r[0] == 'soV': t = ('SO', r[1] - 2)
            elif r[0] == 'uspF': t = ('USp', 2 * r[1])
            else: return None
            if rd.get(v, t) != t:
                # SU(2) may read as USp(2) on one edge only if consistent
                return None
            rd[v] = t
        if edge_mul(nodes[a][0], nodes[b][0], ia, ib) != 1: return None
    return rd


def features(nodes, edges):
    f = set()
    for k, y, r in nodes:
        if k[0] == 'A' and k[1] >= 3 and k != ('A', 4): f.add('SU(N>=3)')
        if k == ('G', 7): f.add('G2')
        if k == ('O', 4): f.add('SO(4)=SU(2)^2 (3-gon)')
    for a, b, ia, ib in edges:
        for v, i in ((a, ia), (b, ib)):
            k = nodes[v][0]
            if i == 'S': f.add('SO(7) spinor')
            if i == 'adj': f.add('SO(3)=SU(2) adjoint')
            if i == 'L2' and k == ('C', 4): f.add('SO(5)=USp(4)')
            if i == 'L2' and k == ('A', 4): f.add('SO(6)=SU(4)')
            if k == ('A', 4) and i == 'F': f.add('SU(N>=3)')
    return sorted(f)


def tree_desc(nodes, edges):
    n = len(nodes)
    adj = [[] for _ in range(n)]
    for a, b, *_ in edges: adj[a].append(b); adj[b].append(a)
    deg = [len(x) for x in adj]
    return {'n_nodes': n, 'max_degree': max(deg),
            'degree_sequence': sorted(deg, reverse=True),
            'branch_points': sum(1 for d in deg if d >= 3)}


def main(spor_pkl, out):
    found, stats = pickle.load(open(spor_pkl, 'rb'))
    entries = []
    for c, (M, nodes, edges) in sorted(found.items(), key=lambda x: (x[1][0], len(x[1][1]), x[0])):
        nth, nlab = count_theories(nodes, edges)
        ok, info = check_all(nodes, edges)
        assert ok, info
        fs0 = [fill_table(k)[r][0] for k, y, r in nodes]
        names, hy = render(nodes, edges, fs0)
        rd = sousp_reading(nodes, edges)
        nfac = sum(2 if k == ('O', 4) else 1 for k, y, r in nodes)
        e = {
            'max_label': M, 'skeleton': show(nodes, edges), 'canonical': c,
            'n_factors': nfac, **tree_desc(nodes, edges),
            'nodes': [{'factor': kname(k) if k != ('O', 4) else 'SU(2)xSU(2) [SO(4)]', 'label': y,
                       'residual': r, 'local_fills': [node_desc(k, f) for f in fill_table(k)[r]]}
                      for k, y, r in nodes],
            'edges': [{'a': a, 'b': b, 'irrep_a': ia, 'irrep_b': ib,
                       'half': edge_mul(nodes[a][0], nodes[b][0], ia, ib) == 1} for a, b, ia, ib in edges],
            'example_content': {'factors': names, 'hypers': hy},
            'features': features(nodes, edges),
            'pure_SO_USp': rd is not None,
            'theories_up_to_automorphism': nth, 'labelled_fill_and_triality_choices': nlab,
            'verified_exact': True}
        if rd is not None:
            e['sousp_labels'] = [rd.get(i) for i in range(len(nodes))]
        entries.append(e)
    # L = 0 members of the SO(8)-USp(6) trunk families: max label 6 and an SO(8) - USp(6) edge
    # (the two label-6 vertices are then the two end vertices, every other label is < 6)
    trunk0 = []
    rest = []
    for e in entries:
        ns = e['nodes']
        t0 = e['max_label'] == 6 and any({ns[d['a']]['factor'], ns[d['b']]['factor']} == {'SO(8)', 'USp(6)'}
                                         for d in e['edges'])
        (trunk0 if t0 else rest).append(e)
    for i, e in enumerate(rest): e['id'] = 'S%03d' % (i + 1)
    for i, e in enumerate(trunk0): e['id'] = 'T0-%03d' % (i + 1); e['trunk_family_member'] = 'L=0'
    json.dump(rest, open(out + '/sporadic.json', 'w'), indent=1)
    json.dump(trunk0, open(out + '/trunk_L0_members.json', 'w'), indent=1)
    entries = rest
    # summary tables
    by_M = collections.Counter(e['max_label'] for e in entries)
    by_n = collections.Counter(e['n_factors'] for e in entries)
    by_feat = collections.Counter(' + '.join(e['features']) or 'pure SO-USp' for e in entries)
    by_deg = collections.Counter(e['max_degree'] for e in entries)
    th_M = collections.Counter()
    for e in entries: th_M[e['max_label']] += e['theories_up_to_automorphism']
    # pure SO-USp label trees (comparison with scripts/sousp_bounds.py)
    sous = {}
    for e in entries:
        if e['pure_SO_USp']:
            key = json.dumps(sorted(map(tuple, e['sousp_labels'])) + [e['degree_sequence']])
            sous.setdefault(e['max_label'], set()).add(e['canonical'])
    summary = {
        'note': 'genuine sporadic skeleta (non-Dynkin, non-affine 2-gon trees without plateau, '
                'excluding the L=0 members of the SO(8)-USp(6) trunk families: %d, see '
                'trunk_L0_members.json); plus the 3 rare theories (rare.json)' % len(trunk0),
        'skeleta': len(entries),
        'theories_up_to_automorphism': sum(e['theories_up_to_automorphism'] for e in entries),
        'by_max_label': dict(sorted(by_M.items())),
        'theories_by_max_label': dict(sorted(th_M.items())),
        'by_number_of_factors': dict(sorted(by_n.items())),
        'by_features': dict(sorted(by_feat.items(), key=lambda x: -x[1])),
        'by_max_degree': dict(sorted(by_deg.items())),
        'pure_SO_USp_by_max_label': {M: len(v) for M, v in sorted(sous.items())},
        'search_stats': stats,
    }
    json.dump(summary, open(out + '/sporadic_summary.json', 'w'), indent=1)
    print(json.dumps({k: v for k, v in summary.items() if k != 'search_stats'}, indent=1))
    return entries


def trunks(out):
    G = Gen(6)
    T, ends = plateau_analyse(6, G)
    res = {'plateau_label': 6, 'trunk': 'SO(8) - USp(6) alternating, half-bifundamentals, exactly balanced',
           'trunk_vertex_types': [[kname(h1[1]), kname(k), kname(h2[1]), r] for k, h1, h2, r in T], 'ends': {}}
    for (kt, ke, eo), (grp, X) in ends.items():
        st = (ke, eo[4], (eo[1], kt, eo[0]), 6, True)
        r = G.node(*st)
        L = []
        for (y, key) in r:
            if y != 6: continue
            for t in items_fixed(G, st, (y, key)):
                nodes, edges = tree_to_graph(t)
                L.append({'class': end_shape(key), 'end': show(nodes, edges)})
        res['ends']['%s end vertex at a %s trunk vertex' % (kname(ke), kname(kt))] = sorted(L, key=lambda x: (x['class'], x['end']))
    so8 = res['ends']['SO(8) end vertex at a USp(6) trunk vertex']
    usp6 = res['ends']['USp(6) end vertex at a SO(8) trunk vertex']
    nX = sum(1 for x in so8 if x['class'] == 'X')
    nS = len(so8); nU = len(usp6)
    res['exotic_family_count'] = {
        'exotic_SO8_ends': nX, 'all_SO8_ends': nS, 'USp6_ends': nU,
        'families (unordered end pairs with >= 1 exotic end)':
            nX * (nX + 1) // 2 + nX * (nS - nX) + nX * nU}
    json.dump(res, open(out + '/trunk_families.json', 'w'), indent=1)
    print(res['exotic_family_count'])


def cyc(out, Cmax=40):
    from core import all_kinds
    kinds = all_kinds(Cmax)
    res = {'cycles': {}, 'double_edges': []}
    for c in range(1, Cmax + 1):
        V, arcs = transfer(c, kinds)
        comps = [s for s in sccs(len(V), arcs) if len(s) > 1 or s[0] in arcs[s[0]]]
        if comps:
            res['cycles'][c] = [sorted({kname(V[i][0]) + '(%s|%s)' % (V[i][1][2][0], V[i][2][2][0])
                                        for i in comp}) for comp in comps]
    seen = set()
    for a, b, combo, ra, rb in double_edges(Cmax):
        # normal form: a w=2 hyper = two half-hypers
        halves = tuple(sorted((e[0], e[1]) for e in combo for _ in range(2 if (e[5] == 2) else 1)
                              if e[2] == 1 or e[5] == 2))
        fulls = tuple(sorted((e[0], e[1]) for e in combo if e[2] == 2 and e[5] == 1))
        key = (a, b, halves, fulls)
        if key in seen: continue
        seen.add(key)
        res['double_edges'].append({'a': kname(a), 'b': kname(b), 'half_hypers': halves,
                                    'full_hypers': fulls, 'residual_a': ra, 'residual_b': rb})
    json.dump(res, open(out + '/cycles.json', 'w'), indent=1)


if __name__ == '__main__':
    out = sys.argv[2]
    main(sys.argv[1], out)
    trunks(out)
    cyc(out)
