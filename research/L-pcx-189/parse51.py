import re,sys
src=open(sys.argv[1]).read()
L={}
for m in re.finditer(r'def l(\d+) : KLine V := (.*)',src):
    n=int(m.group(1)); body=m.group(2)
    terms=[]
    for t in re.findall(r'\(\{([^}]*)\} : KTerm V\)',body):
        lits=re.findall(r'\(\((\d), (\d)\), (true|false)\)',t)
        terms.append(tuple(sorted(((int(a),int(b)),c=='true') for a,b,c in lits)))
    if body.strip().startswith('(∅') or body.strip()=='∅': terms=[]
    L[n]=terms
def s(l):
    (i,h),b=l; return ('' if b else '~')+f'p{i}{h}'
for n in sorted(L):
    print(n, ' | '.join('&'.join(s(l) for l in t) for t in L[n]) or 'EMPTY')
