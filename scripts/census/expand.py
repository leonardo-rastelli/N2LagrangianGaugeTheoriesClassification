"""Expand a skeleton (2-gon tree with node kinds, residual budgets and the irreps used on each
edge) into theories: a local fill at every node and, at SO(8) nodes, a choice of 8v/8s/8c for
every 8-dimensional incidence.  Count them up to the outer automorphisms of every factor
(SO(8) triality S3; S <-> C of SO(2n), n >= 5; SU conjugation is trivial on trees) and up to
automorphisms of the tree.  Also renders contents and checks them exactly (verify.py)."""
import itertools
from core import local_units, fill_table, unit_name, kname, lie_type
from verify import content, conformal, edge_mul, irrep_weight

PERMS3 = list(itertools.permutations('vsc'))


def so8_unit_tag(k, u):
    """tag of an SO(8) local unit: 'v' (omega1), 's' (omega4), 'c' (omega3) or None"""
    w = u[0]
    if w == (1, 0, 0, 0): return 'v'
    if w == (0, 0, 0, 1): return 's'
    if w == (0, 0, 1, 0): return 'c'
    return None


def node_desc(k, fill, sigma=None):
    """canonical-izable description of the local fill under an outer automorphism"""
    us = local_units(k)
    items = []
    for i, m in enumerate(fill):
        if not m: continue
        nm = unit_name(k, us[i])
        if k == ('O', 8) and sigma is not None:
            t = so8_unit_tag(k, us[i])
            if t: nm = '8' + sigma[t]
        items.append((nm, m))
    return tuple(sorted(items))


def dn_swap(k, fill):
    """S <-> C swap for SO(2n), n >= 5"""
    us = local_units(k)
    names = [unit_name(k, u) for u in us]
    f2 = list(fill)
    if 'S[%d]' % 0 in names: pass
    iS = [i for i, n in enumerate(names) if n.lstrip('1/2 ').startswith('S[')]
    iC = [i for i, n in enumerate(names) if n.lstrip('1/2 ').startswith('C[')]
    if len(iS) == 1 and len(iC) == 1:
        a, b = iS[0], iC[0]
        f2[a], f2[b] = fill[b], fill[a]
    return tuple(f2)


def theories(nodes, edges):
    """all labelled theories of a skeleton.  nodes: (k, y, res); edges (a, b, ia, ib).
    yields (fills, tags) with tags[(edge index, end)] in 'vsc' for SO(8) ends."""
    fills = [fill_table(k)[r] for k, y, r in nodes]
    so8_inc = [(e, end) for e, (a, b, ia, ib) in enumerate(edges)
               for end, v in ((0, a), (1, b)) if nodes[v][0] == ('O', 8)]
    for fs in itertools.product(*fills):
        for tg in itertools.product('vsc', repeat=len(so8_inc)):
            yield fs, dict(zip(so8_inc, tg))


def canon_theory(nodes, edges, fs, tags):
    n = len(nodes)
    adj = [[] for _ in range(n)]
    for e, (a, b, ia, ib) in enumerate(edges):
        adj[a].append((b, e, 0, ia, ib)); adj[b].append((a, e, 1, ib, ia))

    def autos(v):
        k = nodes[v][0]
        if k == ('O', 8): return [dict(zip('vsc', p)) for p in PERMS3]
        return [None]

    def enc(v, p, pe):
        """rooted encoding of the subtree at v (parent p via edge pe), minimised over Aut(v)"""
        k, y, r = nodes[v]
        kids = [(enc(u, v, (e, 1 - end)), e, end, iv, iu) for u, e, end, iv, iu in adj[v] if u != p]
        best = None
        for sg in autos(v):
            f = fs[v]
            if k[0] == 'O' and k[1] % 2 == 0 and k[1] >= 10:
                cand_f = [node_desc(k, f), node_desc(k, dn_swap(k, f))]
                desc = min(cand_f)
            else:
                desc = node_desc(k, f, sg)
            def tg(e, end):
                t = tags.get((e, end))
                return '' if t is None else (sg[t] if sg else t)
            ptag = tg(*pe) if pe is not None else ''
            ch = sorted('%s%s/%s:%s' % (iv, tg(e, end), iu, ce) for ce, e, end, iv, iu in kids)
            s = '(%s%d|%s|%s|%s)' % (k[0], k[1], ptag, desc, ','.join(ch))
            if best is None or s < best: best = s
        return best

    M = max(nd[1] for nd in nodes)
    return min(enc(v, None, None) for v in range(n) if nodes[v][1] == M)


def count_theories(nodes, edges, limit=200000):
    seen = set(); total = 0
    for fs, tags in theories(nodes, edges):
        total += 1
        if total > limit: return None, total
        seen.add(canon_theory(nodes, edges, fs, tags))
    return len(seen), total


def render(nodes, edges, fs, tags=None):
    """human-readable content: factors and hypers"""
    names = []
    for i, (k, y, r) in enumerate(nodes):
        names.append(('SU(2)^2' if k == ('O', 4) else kname(k)) + '_%d' % i)
    hy = []
    for e, (a, b, ia, ib) in enumerate(edges):
        ka, kb = nodes[a][0], nodes[b][0]
        if ('O', 4) in (ka, kb):
            hy.append('1/2 (2,2,4) of %s x %s' % (names[a], names[b])); continue
        mul = edge_mul(ka, kb, ia, ib)
        def nm(k, i, tag):
            from core import roles
            for rr, l, d, ii in roles(k):
                if ii == i: return ('%d' % d) + (tag or '')
        ta = (tags or {}).get((e, 0)); tb = (tags or {}).get((e, 1))
        hy.append('%s(%s,%s) of %s x %s' % ('1/2 ' if mul == 1 else '', nm(ka, ia, ta), nm(kb, ib, tb),
                                           names[a], names[b]))
    for i, (k, y, r) in enumerate(nodes):
        if r:
            d = node_desc(k, fs[i])
            hy.append(' + '.join('%d x %s' % (m, u) for u, m in d) + ' of ' + names[i])
    return names, hy


def check_all(nodes, edges):
    kinds = [k for k, y, r in nodes]
    E = [(a, b, ia, ib, edge_mul(kinds[a], kinds[b], ia, ib)) for a, b, ia, ib in edges]
    for fs in itertools.product(*[fill_table(k)[r] for k, y, r in nodes]):
        facs, hy = content(kinds, E, list(fs))
        ok, info = conformal(facs, hy)
        if not ok: return False, info
    return True, None
