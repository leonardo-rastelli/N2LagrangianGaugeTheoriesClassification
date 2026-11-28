"""Generate the LaTeX tables of the note (Notes/lean_catalogue.tex) from data/census/*.json.
Usage: gen_tex_tables.py OUTPUT_DIR"""
import json, re, sys, os
D = os.path.join(os.path.dirname(__file__), '..', '..', 'data', 'census')
OUT = sys.argv[1]

def kname(f):
    if f.startswith('SU(2)xSU(2)'): return r'\SO{4}'
    if f == 'G2': return r'\Gtwo'
    m = re.match(r'(SU|USp|SO)\((\d+)\)', f)
    return {'SU': r'\SU', 'USp': r'\USp', 'SO': r'\SO'}[m.group(1)] + '{' + m.group(2) + '}'

def tag(f, r):
    """tag for the irrep r used at a node of kind f (None = defining)."""
    if r in ('F', 'V', '7'): return None
    if r == 'S': return 's'
    if r == 'adj': return '3'
    if r == 'L2': return '5' if f.startswith('USp(4)') else '6'
    raise ValueError((f, r))

def render(s):
    nodes, edges = s['nodes'], s['edges']
    adj = {i: [] for i in range(len(nodes))}
    for e in edges:
        adj[e['a']].append((e['b'], e['irrep_a'], e['irrep_b'], e['half']))
        adj[e['b']].append((e['a'], e['irrep_b'], e['irrep_a'], e['half']))
    def go(i, p, ptag, ctag, full):
        n = nodes[i]
        t = kname(n['factor'])
        if ctag: t += r'_{\mathbf{' + ctag + '}}'
        t = '$' + t + '$'
        if n['residual']: t += r'\res{' + str(n['residual']) + '}'
        kids = [go(j, i, tag(n['factor'], ri), tag(nodes[j]['factor'], rj), not h)
                for (j, ri, rj, h) in adj[i] if j != p]
        if kids: t += r'[\allowbreak ' + r',\allowbreak '.join(kids) + ']'
        pre = ''
        if full: pre += r'\full'
        if ptag: pre += r'\ptag{' + ptag + '}'
        return pre + t
    return go(0, None, None, None, False)

sp = json.load(open(os.path.join(D, 'sporadic.json')))
with open(os.path.join(OUT, 'sporadic_table.tex'), 'w') as f:
    for s in sp:
        f.write(f"{s['id']} & {s['max_label']} & {s['n_factors']} & {s['theories_up_to_automorphism']} & {render(s)} \\\\\n")

# trunk ends, parsed from the Lean literals in Catalogue/Data.lean (exactly what Lean uses)
LEAN = os.path.join(os.path.dirname(__file__), '..', '..', 'N2Classification', 'Catalogue', 'Data.lean')
src = open(LEAN).read()
def kindname(k, n):
    n = int(n)
    return {'A': f'SU({n+1})', 'B': f'SO({2*n+1})', 'C': f'USp({2*n})', 'D': f'SO({2*n})'}[k]
REP = {'F': 'F', 'V': 'V', 'adj': 'adj', 'L2': 'L2', 'S': 'S', 'seven': '7'}
def parse_list(name):
    body = src[src.index(f'def {name}'):]
    body = body[:body.index(']⟩]') + 3]
    out = []
    for sk in re.findall(r'⟨\[(.*?)\], \[(.*?)\]⟩', body):
        nodes = []
        for m in re.finditer(r'⟨\.fac \(\.([ABCD]) (\d+)\), (\d+), (\d+)⟩|⟨\.so4, (\d+), (\d+)⟩|⟨\.fac \.G2, (\d+), (\d+)⟩', sk[0]):
            if m.group(1): nodes.append({'factor': kindname(m.group(1), m.group(2)), 'residual': int(m.group(4))})
            elif m.group(5): nodes.append({'factor': 'SU(2)xSU(2) [SO(4)]', 'residual': int(m.group(6))})
            else: nodes.append({'factor': 'G2', 'residual': int(m.group(8))})
        edges = [{'a': int(a), 'b': int(b), 'irrep_a': REP[ra], 'irrep_b': REP[rb], 'half': h == 'true'}
                 for a, b, ra, rb, h in re.findall(r'⟨(\d+), (\d+), \.(\w+), \.(\w+), (true|false)⟩', sk[1])]
        out.append({'nodes': nodes, 'edges': edges})
    return out
CLS = {}
for e in tf_ends if False else []: pass
for name, fn in [('so8Ends', 'so8_ends.tex'), ('usp6Ends', 'usp6_ends.tex')]:
    L = parse_list(name)
    with open(os.path.join(OUT, fn), 'w') as f:
        for i, s in enumerate(L):
            f.write(f"{i+1} & {render(s)} \\\\\n")
    print(name, len(L))
