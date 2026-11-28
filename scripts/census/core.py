"""Census engine, part 1: node kinds, [BT] Table 3 roles and 2-gon edge options, local fills.

Units.  Dynkin index l normalised by l(fund SU(N)) = 1 (so l(adj) = 2h^v, l(vect SO) = 2).
A full hyper in R contributes 2 l(R), a half-hyper l(R); the budget of a factor is
T = 2 l(adj) = 4 h^v.  A 2-gon R_a (x) R_b contributes mul * l_a(R_a) * dim(R_b) at a
(mul = 1 half, 2 full).  Conformal  <=>  at every node  sum of contributions = T.

Kinds (one per simple factor, low-rank identifications fixed once and for all):
  ('A', N)  SU(N), N >= 2      (SU(2) = USp(2) = Spin(3), SU(4) = Spin(6))
  ('C', N)  USp(N), N >= 4 even (USp(4) = Spin(5); B2 is never used)
  ('O', N)  SO(N), N >= 7     (SO(8): the three 8-dim irreps all play the role soV 8)
  ('G', 7)  G2
F4, E6, E7, E8 are isolated ([BT]; `exceptional_isolated_all`) and only occur as single nodes.
The rare 2-gons (SU(3)_adj x SU(2), SO(9)_S x USp(6), G2 x SU(4)) are excluded here: their
connected theories are exactly the three rare theories (`*_connected`).
"""
import sys, os
from functools import lru_cache
from fractions import Fraction
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import lie  # noqa: E402


def kname(k):
    t, N = k
    return {'A': 'SU(%d)', 'C': 'USp(%d)', 'O': 'SO(%d)', 'G': 'G2'}[t] % ((N,) if t != 'G' else ())


def budget(k):
    t, N = k
    if t == 'A': return 4 * N
    if t == 'C': return 2 * N + 4
    if t == 'O': return 4 * (N - 2)   # SO(4): the virtual node SU(2)^2 of the 3-gon, 8 = saturated
    if t == 'G': return 16
    raise ValueError(k)


def lie_type(k):
    """(Cartan type, rank) for lie.Alg."""
    t, N = k
    if t == 'A': return ('A', N - 1)
    if t == 'C': return ('C', N // 2)
    if k == ('O', 4): return ('A', 1)
    if t == 'O': return ('B', (N - 1) // 2) if N % 2 else ('D', N // 2)
    if t == 'G': return ('G', 2)


# ---------------------------------------------------------------- roles ([BT] Table 3)
# A role is (name, param): ('suF', N), ('uspF', m) [dim 2m], ('soV', N), ('so7S', 0), ('g2F', 0).
# Each role occurrence at a kind: (role, l, dim, irrep-id).  irrep-id names the labelled irrep
# used at that factor: 'F' fundamental/defining, 'V' vector, 'adj' (SU(2) adjoint = SO(3)
# vector), 'L2' (Lambda^2 of SU(4) = SO(6) vector; 5 of USp(4) = SO(5) vector), 'S' spinor of
# SO(7), '7' of G2.
def roles(k):
    t, N = k
    out = []
    if t == 'A':
        out.append((('suF', N), 1, N, 'F'))
        if N == 2:
            out.append((('uspF', 1), 1, 2, 'F'))
            out.append((('soV', 3), 4, 3, 'adj'))
        if N == 4:
            out.append((('soV', 6), 2, 6, 'L2'))
    elif t == 'C':
        out.append((('uspF', N // 2), 1, N, 'F'))
        if N == 4:
            out.append((('soV', 5), 2, 5, 'L2'))
    elif t == 'O':
        out.append((('soV', N), 2, N, 'V'))
        if N == 7:
            out.append((('so7S', 0), 2, 8, 'S'))
    elif t == 'G':
        out.append((('g2F', 0), 2, 7, '7'))
    return out


def bt_full(ra, rb):
    (a, p), (b, q) = ra, rb
    if a == 'suF' and b == 'suF': return p <= 2 * q and q <= 2 * p
    if a == 'suF' and b == 'soV': return q <= 2 * p and p + 2 <= q
    if a == 'suF' and b == 'uspF': return q <= p and p <= 2 * q + 2
    if a == 'uspF' and b == 'uspF': return p <= q + 1 and q <= p + 1
    if a == 'so7S' and b == 'suF': return q in (4, 5)
    return False


def bt_half(ra, rb):
    (a, p), (b, q) = ra, rb
    if a == 'soV' and b == 'uspF': return p <= 4 * q + 4 and 2 * q + 4 <= 2 * p
    if a == 'so7S' and b == 'uspF': return 1 <= q <= 5
    if a == 'g2F' and b == 'uspF': return 1 <= q <= 4
    return False


def pseudo(role):
    return role[0] == 'uspF'


@lru_cache(None)
def edge_options(ku, kv):
    if ('O', 4) in (ku, kv):
        # virtual SO(4) = SU(2) x SU(2) of the 3-gon 1/2(2,2,4): only towards USp(4) (the other
        # 3-gons and SO(4)-SU(2) pairings are trifundamentals: the SU(2) family, excluded here)
        other = kv if ku == ('O', 4) else ku
        if other != ('C', 4): return ()
    return _edge_options(ku, kv)


def _edge_options(ku, kv):
    """2-gon hypers between a node of kind ku and one of kind kv (both admissible, rare rows
    excluded).  Returns tuples (iu, iv, mul, cost_u, cost_v, w) with w = edgeW (1 or 2):
    half-hyper: mul 1, w 1; full hyper in a pseudoreal (SO/G2/S7 x USp) pair: mul 2, w 2
    (= two half-hypers, a double edge); other full hypers: mul 2, w 1.  Deduplicated by the
    labelled irreps (iu, iv) and mul."""
    seen = {}
    for ra, la, da, ia in roles(ku):
        for rb, lb, db, ib in roles(kv):
            half = bt_half(ra, rb) or bt_half(rb, ra)
            full = bt_full(ra, rb) or bt_full(rb, ra)
            if half:
                seen[(ia, ib, 1)] = (ia, ib, 1, la * db, lb * da, 1)
                seen[(ia, ib, 2)] = (ia, ib, 2, 2 * la * db, 2 * lb * da, 2)
            if full:
                seen[(ia, ib, 2)] = (ia, ib, 2, 2 * la * db, 2 * lb * da, 1)
    return tuple(sorted(seen.values()))


# ---------------------------------------------------------------- local matter
def _units_lie(k):
    g = lie.Alg(*lie_type(k))
    seen = {}
    for a, d, l, typ in lie.admissible(g):
        key = min(tuple(a), tuple(g.conj(a)))
        c = l if typ == 'p' else 2 * l
        assert c.denominator == 1
        if c <= budget(k):
            seen[key] = (key, d, int(c), typ)
    return sorted(seen.values(), key=lambda u: (u[2], u[0]))


def _units_formula(k):
    """Phase 2 (Targets/Families.lean) local irreps at large rank."""
    t, N = k
    z = lambda i, v=1: tuple(v if j == i else 0 for j in range(r))
    if t == 'A':
        r = N - 1
        return [(z(0), N, 2, 'c'), (z(1), N * (N - 1) // 2, 2 * (N - 2), 'c'),
                (z(0, 2), N * (N + 1) // 2, 2 * (N + 2), 'c'),
                (tuple([1] + [0] * (r - 2) + [1]), N * N - 1, 4 * N, 'r')]
    if t == 'C':
        r = N // 2
        return [(z(0), N, 1, 'p'), (z(1), N * (N - 1) // 2 - 1, 2 * (N - 2), 'r'),
                (z(0, 2), N * (N + 1) // 2, 2 * (N + 2), 'r')]
    if t == 'O':
        r = N // 2
        return [(z(0), N, 4, 'r'), (z(1), N * (N - 1) // 2, 4 * (N - 2), 'r')]


@lru_cache(None)
def local_units(k):
    if k == ('O', 4): return ()
    return _local_units(k)


def _local_units(k):
    """Node-local irreps of kind k with cost <= budget: (canonical weight, dim, cost, FS type).
    Pseudoreal irreps counted in half-hypers, others in full hypers."""
    t, N = k
    big = (t == 'A' and N >= 14) or (t == 'C' and N >= 22) or (t == 'O' and N >= 22)
    return tuple(_units_formula(k) if big else _units_lie(k))


def unit_name(k, u):
    """Human-readable name of a local unit."""
    w, d, c, typ = u
    t, N = k
    nz = [(i, x) for i, x in enumerate(w) if x]
    if t == 'A':
        r = N - 1
        names = {}
        for nm, pats in [('adj', [((0, 1), (r - 1, 1))]), ('L3', [((2, 1),), ((r - 3, 1),)]),
                         ('S2', [((0, 2),), ((r - 1, 2),)]), ('L2', [((1, 1),), ((r - 2, 1),)]),
                         ('F', [((0, 1),), ((r - 1, 1),)])]:
            for p in pats: names[p] = nm
        if N == 2: names = {((0, 1),): 'F', ((0, 2),): 'adj'}
        nm = names.get(tuple(nz))
    elif t == 'C':
        names = {((0, 1),): 'F', ((1, 1),): 'L2', ((0, 2),): 'adj', ((2, 1),): 'L3'}
        nm = names.get(tuple(nz))
        if N == 4 and tuple(nz) == ((1, 1),): nm = 'V5'
        if N == 4 and tuple(nz) == ((0, 1), (1, 1)): nm = '16'
    elif t == 'O':
        r = len(w)
        names = {((0, 1),): 'V', ((1, 1),): 'adj'}
        if N % 2: names[((r - 1, 1),)] = 'S'
        else: names[((r - 1, 1),)] = 'S'; names[((r - 2, 1),)] = 'C'
        if N == 8: names[((r - 1, 1),)] = 'S'; names[((r - 2, 1),)] = 'C'
        nm = names.get(tuple(nz))
    elif t == 'G':
        nm = {((0, 1),): '7', ((1, 1),): 'adj'}.get(tuple(nz))
    if nm is None: nm = 'w' + ''.join(map(str, w))
    return ('1/2 ' if typ == 'p' else '') + nm + ('[%d]' % d)


@lru_cache(None)
def fill_table(k, extra=()):
    """fills[r] = list of local contents (tuples of multiplicities over local_units(k) + extra)
    with total cost r, for 0 <= r <= budget(k).  `extra` = additional (name, cost) units
    (the SO(4)-pair decoration 1/2(2,2,4) at USp(4))."""
    units = [u[2] for u in local_units(k)] + [c for _, c in extra]
    T = budget(k)
    tab = [[] for _ in range(T + 1)]
    def rec(i, rem, acc):
        if i == len(units):
            tab[T - rem].append(tuple(acc)); return
        c = units[i]
        for m in range(rem // c + 1):
            rec(i + 1, rem - m * c, acc + [m])
    rec(0, T, [])
    return tab


def fill_names(k, fill, extra=()):
    us = list(local_units(k))
    names = [unit_name(k, u) for u in us] + [n for n, _ in extra]
    return {names[i]: m for i, m in enumerate(fill) if m}


@lru_cache(None)
def fillable(k):
    """frozenset of residual budgets that local matter can fill exactly at kind k."""
    tab = fill_table(k)
    return frozenset(r for r in range(len(tab)) if tab[r])


# The 3-gon 1/2(2,2,4) of SU(2) x SU(2) x USp(4) saturates both SU(2)'s; it is treated as a
# virtual node ('O', 4) = SO(4) = SU(2)^2 joined to USp(4) by a half-bifundamental (cost 4 at
# USp(4), 8 = budget at SO(4)), as in [BT] ("allow an SO(4) node").
SO4_EXTRA = ()


def label(k, used):
    """Clean label Y (Semisimple/FinalClean.lean: Yc).  `used` = list of (irrep-id at k,
    partner kind, partner irrep-id) of the 2-gons at k."""
    t, N = k
    if t == 'A' and N == 2:
        return 1 if any(i == 'adj' for i, _, _ in used) else 2
    if k == ('C', 4):
        HF = any(i == 'F' and pk != ('O', 4) for i, pk, _ in used)   # 2-gons only
        HB = any(i == 'L2' and pk[0] in 'AC' and roles_has_uspF(pk, pi) for i, pk, pi in used)
        return 4 if HF and not HB else 3
    if t == 'G': return 4
    if t == 'O': return N - 2
    return N


def roles_has_uspF(pk, pi):
    """partner irrep pi at kind pk plays uspF m with m >= 2"""
    for r, l, d, i in roles(pk):
        if i == pi and r[0] == 'uspF' and r[1] >= 2:
            return True
    return False


def all_kinds(Ymax):
    """kinds whose (largest possible) clean label is <= Ymax."""
    ks = [('A', N) for N in range(2, Ymax + 1)] + ([('O', 4)] if Ymax >= 2 else [])
    ks += [('C', N) for N in range(4, Ymax + 1, 2)]
    ks += [('O', N) for N in range(7, Ymax + 3)]
    if Ymax >= 4: ks.append(('G', 7))
    return ks


def min_label(k):
    t, N = k
    if t == 'A' and N == 2: return 1
    if k == ('C', 4): return 3
    if t == 'G': return 4
    if t == 'O': return N - 2
    return N
