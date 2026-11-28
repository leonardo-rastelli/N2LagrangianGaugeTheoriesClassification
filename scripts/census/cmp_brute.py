"""Compare brute.py (no monotonicity assumption) with gen.py on trees with <= NMAX nodes and
labels <= L.  Usage: python3 brute.py NMAX L && python3 cmp_brute.py NMAX L"""
import sys, pickle
from gen import run, show
NM, L = int(sys.argv[1]), int(sys.argv[2])
br = pickle.load(open('/tmp/brute_%d_%d.pkl' % (NM, L), 'rb'))
G, found, stats = run(1, L)
g = {c: v for c, v in found.items() if len(v[1]) <= NM}
print('gen', len(g), 'brute', len(br))
for c in set(br) - set(g): print('only brute', show(*br[c]))
for c in set(g) - set(br): print('only gen', show(g[c][1], g[c][2]))
