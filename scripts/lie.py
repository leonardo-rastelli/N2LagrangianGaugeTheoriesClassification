"""Prototype: root data, Weyl dimension, Dynkin index l (l(fund SU(N)) = 1, l(adj) = 2h^v),
Frobenius-Schur type, and enumeration of irreps with small index."""
from fractions import Fraction as F
from itertools import product
import sys

def cartan(t, n):
    A = [[0]*n for _ in range(n)]
    for i in range(n): A[i][i] = 2
    def link(i, j, a_ij=-1, a_ji=-1):
        A[i][j] = a_ij; A[j][i] = a_ji
    if t == 'A':
        for i in range(n-1): link(i, i+1)
    elif t == 'B':  # alpha_n short
        for i in range(n-2): link(i, i+1)
        # A_ij = <a_i^v, a_j>: <a_{n-1}^v, a_n> = -1, <a_n^v, a_{n-1}> = -2
        link(n-2, n-1, -1, -2)
    elif t == 'C':  # alpha_n long
        for i in range(n-2): link(i, i+1)
        link(n-2, n-1, -2, -1)
    elif t == 'D':
        for i in range(n-2): link(i, i+1)
        link(n-3, n-1)
    elif t == 'E':
        # Bourbaki: 1-3-4-5-6(-7-8), 2-4
        edges = [(0,2),(2,3),(3,4),(1,3)] + [(k,k+1) for k in range(4, n-1)]
        for i, j in edges: link(i, j)
    elif t == 'F':  # a1,a2 long; a3,a4 short
        link(0,1); link(1,2,-1,-2); link(2,3)
    elif t == 'G':  # a1 short, a2 long
        link(0,1,-3,-1)
    return A

def sym_d(t, n):
    """(alpha_j, alpha_j)/2 with long roots = 1."""
    if t == 'B': return [F(1)]*(n-1) + [F(1,2)]
    if t == 'C': return [F(1,2)]*(n-1) + [F(1)]
    if t == 'F': return [F(1),F(1),F(1,2),F(1,2)]
    if t == 'G': return [F(1,3), F(1)]
    return [F(1)]*n

def pos_roots(A):
    n = len(A)
    simple = [tuple(1 if k == i else 0 for k in range(n)) for i in range(n)]
    roots = set(simple); layer = list(simple)
    while layer:
        new = []
        for b in layer:
            for i in range(n):
                pair = sum(b[j]*A[i][j] for j in range(n))  # <b, a_i^v>
                p = 0
                while True:
                    c = tuple(b[k] - (p+1)*(k == i) for k in range(n))
                    if c in roots: p += 1
                    else: break
                if p - pair > 0:
                    c = tuple(b[k] + (k == i) for k in range(n))
                    if c not in roots:
                        roots.add(c); new.append(c)
        layer = new
    return sorted(roots, key=sum)

def transpose(A): return [list(r) for r in zip(*A)]

def inv(M):
    n = len(M); M = [[F(x) for x in r] + [F(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0); M[c], M[p] = M[p], M[c]
        pv = M[c][c]; M[c] = [x/pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]; M[r] = [x - f*y for x, y in zip(M[r], M[c])]
    return [r[n:] for r in M]

class Alg:
    def __init__(s, t, n):
        s.t, s.n = t, n
        s.A = cartan(t, n); s.d = sym_d(t, n)
        s.corts = pos_roots(transpose(s.A))     # positive coroots in simple-coroot basis
        s.roots = pos_roots(s.A)
        Ai = inv(s.A)
        # G_ij = (w_i, w_j); w_i = sum_k (A^-1)_{ki}?  (w_i, a_j^v) = delta -> w_i = sum_k (A^{-1})_{ik} a_k ...
        # alpha_j = sum_k A_kj w_k  =>  w = (A^T)^{-1} alpha ... we verify via G A = diag(d)
        s.G = [[sum(Ai[k][i]*s.d[k]*0 for k in range(n)) for i in range(n)] for _ in range(n)]
        s.G = [[Ai[i][j]*s.d[i] for j in range(n)] for i in range(n)]
        # check G A = diag(d)
        for i in range(n):
            for j in range(n):
                v = sum(s.G[i][k]*s.A[k][j] for k in range(n))
                assert v == (s.d[j] if i == j else 0), (t, n, i, j, v)
        s.dimg = n + 2*len(s.roots)
        s.rho = [1]*n
    def dim(s, a):
        num = 1; den = 1
        for c in s.corts:
            num *= sum((a[i]+1)*c[i] for i in range(s.n)); den *= sum(c)
        assert num % den == 0
        return num // den
    def cas(s, a):
        return sum(a[i]*(a[j]+2)*s.G[i][j] for i in range(s.n) for j in range(s.n))
    def idx(s, a):
        v = F(s.dim(a))*s.cas(a)/s.dimg
        return v
    def conj(s, a):
        t, n = s.t, s.n
        if t == 'A': return tuple(reversed(a))
        if t == 'D' and n % 2 == 1: return tuple(a[:n-2]) + (a[n-1], a[n-2])
        if t == 'E' and n == 6: return (a[5], a[1], a[4], a[3], a[2], a[0])
        return tuple(a)
    def fs(s, a):
        """'c' complex, 'r' real, 'p' pseudoreal"""
        a = tuple(a)
        if s.conj(a) != a: return 'c'
        h = sum(a[i]*c[i] for c in s.corts for i in range(s.n))  # (lambda, 2 rho^v)
        return 'p' if h % 2 else 'r'
    def hv(s): return s.idx(s.adjw()) / 2
    def adjw(s):
        th = s.roots[-1]
        return tuple(sum(s.A[i][j]*th[j] for j in range(s.n)) for i in range(s.n))

def admissible(alg, cap=None):
    """irreps with l <= 2h^v (non-pseudoreal) or l <= 4h^v (pseudoreal). Search with monotone pruning."""
    hv2 = 2*alg.hv()
    out = []
    def rec(a, i):
        if i == alg.n:
            if any(a):
                l = alg.idx(a); typ = alg.fs(a)
                B = 2*hv2 if typ == 'p' else hv2
                if l <= B: out.append((tuple(a), alg.dim(a), l, typ))
            return
        k = 0
        while True:
            b = a + [k] + [0]*(alg.n - i - 1)
            if alg.idx(b) > 2*hv2: break
            rec(a + [k], i+1); k += 1
    rec([], 0)
    return out

if __name__ == '__main__':
    for t, n in [('G',2),('F',4),('E',6),('E',7),('E',8)] + [(x, k) for x in 'ABCD' for k in range(1, 9) if not (x=='B' and k<2) and not (x=='C' and k<2) and not (x=='D' and k<3)]:
        g = Alg(t, n)
        print(f"{t}{n}: dimg={g.dimg} h^v={g.hv()} adj={g.adjw()}")
        for a, d, l, typ in admissible(g):
            print("   ", a, d, l, typ)

def lean_posroots(A):
    """Exactly the output (including order) of `N2.posRoots` in RootData.lean."""
    n = len(A)
    def single(i): return tuple(1 if k == i else 0 for k in range(n))
    S = [single(i) for i in range(n)]; layer = list(S)
    for _ in range(64):
        Sset = set(S); acc = []
        for b in layer:
            for i in range(n):
                p = 0; cur = b
                for _ in range(4):
                    if cur[i] == 0: break
                    g = tuple(cur[k] - (k == i) for k in range(n))
                    if g in Sset: p += 1; cur = g
                    else: break
                pair = sum(b[j]*A[i][j] for j in range(n))
                if p - pair > 0:
                    g = tuple(b[k] + (k == i) for k in range(n))
                    if g not in acc: acc.append(g)
        if not acc: break
        S = S + acc; layer = acc
    return S

def roots_A(n):
    """Exactly `N2.rootsA n` in ClassicalData.lean (intervals, by decreasing start)."""
    if n == 0: return []
    def prefixes(L):
        if L == 0: return []
        return [tuple([1] + [0]*(L-1))] + [(1,) + p for p in prefixes(L-1)]
    return [(0,) + r for r in roots_A(n-1)] + prefixes(n)

def coroots_C(n):
    """Exactly `N2.corootsC n` in ClassicalData.lean."""
    if n == 0: return []
    def prefixes(L):
        if L == 0: return []
        return [tuple([1] + [0]*(L-1))] + [(1,) + p for p in prefixes(L-1)]
    def mixed(L):
        if L <= 1: return []
        return [tuple([1] + [2]*(L-1))] + [(1,) + p for p in mixed(L-1)]
    return [(0,) + r for r in coroots_C(n-1)] + prefixes(n) + mixed(n)

def roots_C(n):
    """Exactly `N2.rootsC n` in ClassicalData.lean."""
    if n == 0: return []
    L = n
    blk = [tuple([1]*(j+1) + [0]*(L-1-j)) for j in range(L-1)]
    blk += [tuple([1]*(j+1) + [2]*(L-2-j) + [1]) for j in range(L-1)]
    blk += [tuple([2]*(L-1) + [1])]
    return [(0,) + r for r in roots_C(n-1)] + blk

def twoE(L): return [] if L == 0 else [2]*(L-1) + [1]

def block_B(L):
    """Exactly `N2.blockB L`."""
    if L == 0: return []
    if L == 1: return [(1,)]
    return [tuple([1] + [0]*(L-1))] + [(1,) + b for b in block_B(L-1)] + [tuple([2] + twoE(L-1))]

def coroots_B(n):
    """Exactly `N2.corootsB n` in ClassicalData.lean."""
    return [] if n == 0 else [(0,) + r for r in coroots_B(n-1)] + block_B(n)

def root_block_B(L):
    """Exactly `N2.rootBlockB L`."""
    if L == 0: return []
    if L == 1: return [(1,)]
    return [tuple([1] + [0]*(L-1))] + [(1,) + b for b in root_block_B(L-1)] + [tuple([1] + [2]*(L-1))]

def roots_B(n):
    """Exactly `N2.rootsB n` in ClassicalData.lean."""
    return [] if n == 0 else [(0,) + r for r in roots_B(n-1)] + root_block_B(n)

def spD(L): return [2]*(L-2) + [1, 1] if L >= 2 else []

def block_D(L):
    """Exactly `N2.blockD L`."""
    if L <= 1: return []
    if L == 2: return [(1, 0), (0, 1)]
    return [tuple([1] + [0]*(L-1))] + [(1,) + b for b in block_D(L-1)] + [tuple([1] + spD(L-1))]

def roots_D(n):
    """Exactly `N2.rootsD n` in ClassicalData.lean."""
    return [] if n == 0 else [(0,) + r for r in roots_D(n-1)] + block_D(n)

def explicit_roots(t, n, A):
    """The stored (explicit) positive roots / coroots, in the order of the Lean definitions."""
    if t == 'A':
        R = roots_A(n); CR = R
        P = lean_posroots(A)
        assert sorted(R) == sorted(P) and R[-1] == P[-1]
        return R, CR
    if t == 'C':
        R = roots_C(n); CR = coroots_C(n)
        P = lean_posroots(A); CP = lean_posroots(transpose(A))
        assert sorted(R) == sorted(P) and R[-1] == P[-1] and sorted(CR) == sorted(CP)
        return R, CR
    if t in 'BD':
        R = roots_B(n) if t == 'B' else roots_D(n)
        CR = coroots_B(n) if t == 'B' else R
        P = lean_posroots(A); CP = lean_posroots(transpose(A))
        assert sorted(R) == sorted(P) and R[-1] == P[-1] and sorted(CR) == sorted(CP)
        return R, CR
    return lean_posroots(A), lean_posroots(transpose(A))

def lean_data_fields(t, n):
    """cartan, D, dsym, GD, rootsL, corootsL exactly as in the Lean definitions."""
    from math import lcm
    g = Alg(t, n)
    if t in 'EFG':
        D = 1
        for x in [x.denominator for r in g.G for x in r] + [x.denominator for x in g.d]: D = lcm(D, x)
    else:
        D = {'A': n + 1, 'B': 4, 'C': 2, 'D': 4}[t]
    GD = [[int(x*D) for x in r] for r in g.G]
    ds = [int(x*D) for x in g.d]
    R, CR = explicit_roots(t, n, g.A)
    assert sorted(R) == sorted(g.roots) and sorted(CR) == sorted(g.corts)
    fmt = lambda M: "[" + ", ".join("[" + ", ".join(str(x) for x in r) + "]" for r in M) + "]"
    return (f"  cartan := {fmt(g.A)}\n  D := {D}\n  dsym := [{', '.join(map(str, ds))}]\n"
            f"  GD := {fmt(GD)}\n  rootsL := {fmt(R)}\n  corootsL := {fmt(CR)}\n")
