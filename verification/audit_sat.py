"""Hostile exact SAT test, with rechecked witnesses and independently checked DRAT.
Usage: python3 -B audit_sat.py /path/to/cadical /path/to/drat-trim
Finite generic channels only. No assumption of the asserted inequality in CNF.
"""
from pathlib import Path
import sys, subprocess as sp, tempfile, json
from collections import Counter
from itertools import combinations, product
if not __debug__: raise SystemExit("please run without -O")
cadical,drat=[str(Path(p).resolve()) for p in sys.argv[1:3]]
stats=Counter()

def build(m, arities, channels):
    # Side U: selectors and slot men. Side V: private women and testers.
    U,V=[],[]
    typ,base,ex={},{},{}
    def create(side,t,size):
        assert size>0 and t not in typ.values()
        start=len(typ)
        ids=list(range(start,start+size))
        side.extend(ids)
        for a in ids:typ[a]=t
        return ids
    def name(i):return ('S',i)
    S=[]; L=[]
    for i,n in enumerate(arities):
        assert n>=2
        S.append(create(U,name(i),n))
        create(V,('top',i),n-1)
        L.append(create(V,('bottom',i),1)[0])
        base[name(i)]={('top',i):0,('bottom',i):2}
        for t in [('top',i),('bottom',i)]:base[t]={name(i):0}
    for j,(i,a,k,b) in enumerate(channels):
        lo,hi=('low',j),('high',j)
        base[hi]={};base[lo]={}
        total=0
        for role,(g,labels) in enumerate([(i,a),(k,b)]):
            assert len(labels)==arities[g] and all(0<=x<m for x in labels)
            t=('test',j,role)
            base[lo][t]=base[hi][t]=0
            base[name(g)][t]=1
            base[t]={hi:0,name(g):1,lo:2}
            targets=[s for s,x in zip(S[g],labels) for _ in range(m+x if not role else 2*m-x)]
            ex.update(zip(create(V,t,len(targets)),targets))
            total+=len(targets)
        create(U,hi,total-3*m)
        create(U,lo,3*m)
    assert len(U)==len(V) and len(base)==3*len(S)+4*len(channels)
    q={i:{j:base[typ[i]][typ[j]] for j in typ if typ[j] in base[typ[i]]} for i in typ}
    for i,s in ex.items():
        assert q[i][s]==1 and any(q[i][x]==2 for x in q[i])
        q[i][s]=3
        assert q[i][s]>max(r for x,r in q[i].items() if x!=s)
    assert set(ex)<=set(V)
    for i in typ:
        assert q[i] and all(i in q[j] for j in q[i])
        for j in typ:
            if i<j and typ[i]==typ[j]:
                for z in set(typ)-{ex.get(i),ex.get(j)}:
                    assert q[i].get(z)==q[j].get(z)
                for z in typ:
                    if ex.get(z) not in (i,j):assert q[z].get(i)==q[z].get(j)
    return U,V,q,S,L

def solve(case,forced,path):
    U,V,q,S,L=case
    edges=[(u,v) for u in U for v in q[u]]
    X={}; clauses=[]
    for i,(u,v) in enumerate(edges,1):X[u,v]=X[v,u]=i
    # Exactly one edge at every agent. No Hall preprocessing or symmetry cuts.
    for u in U+V:
        row=[X[u,v] for v in q[u]]
        clauses.append(row)
        clauses.extend([[-a,-b] for a,b in combinations(row,2)])
    # For every acceptable edge at least one endpoint receives someone
    # weakly preferred to this potential deviation. Ties are kept.
    for u,v in edges:
        clauses.append(sorted({X[a,t] for a,b in ((u,v),(v,u)) for t in q[a] if q[a][t]<=q[a][b]}))
    if forced is not None:
        clauses.extend([[X[s[t],l]] for s,t,l in zip(S,forced,L)])
    cnf=path/'trial.cnf'; proof=path/'trial.drat'
    cnf.write_text(f'p cnf {len(edges)} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses))
    r=sp.run([cadical,'-q',str(cnf),str(proof)],text=True,capture_output=True,timeout=30)
    assert r.returncode in (10,20),r
    stats['cases']+=1;stats['max_agents']=max(stats['max_agents'],len(U)*2)
    stats['max_cnf_variables']=max(stats['max_cnf_variables'],len(edges))
    if r.returncode==20:
        p=sp.run([drat,str(cnf),str(proof)],capture_output=True,text=True,timeout=30)
        assert p.returncode==0 and 's VERIFIED' in p.stdout,p
        stats['unsat_drat_verified']+=1
        return None
    pos=[int(w) for row in r.stdout.splitlines() if row.startswith('v ') for w in row.split()[1:] if int(w)>0]
    mate={}
    for x in pos:
        u,v=edges[x-1]
        assert u not in mate and v not in mate
        mate[u]=v; mate[v]=u
    assert len(mate)==len(q)
    for u in U:
        for v in q[u]:
            assert not (q[u][v]<q[u][mate[u]] and q[v][u]<q[v][mate[v]])
    chosen=tuple(s.index(mate[l]) for s,l in zip(S,L))
    assert forced is None or forced==chosen
    stats['sat_matchings_replayed']+=1
    return chosen

def test(path,m,n,channels):
    case=build(m,[2]*n,channels)
    choices=list(product(range(2),repeat=n))
    valid={x for x in choices if all(a[x[i]]>=b[x[j]] for i,a,j,b in channels)}
    for x in [None]+choices:
        y=solve(case,x,path)
        assert (y is not None)==(bool(valid) if x is None else x in valid),(m,n,channels,x,y,valid)
        assert y is None or y in valid
        stats['forced' if x is not None else 'free']+=1

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td)
        for a,b in product(product(range(2),repeat=2),repeat=2):
            for n in [1,2]:
                forward=(0,a,n-1,b)
                reverse=(n-1,b,0,a)
                test(tmp,2,n,[forward])
                test(tmp,2,n,[forward,reverse])
        # Tight duplicate-code copies at the smallest K2-label endpoints.
        for n in [1,2]:test(tmp,1,n,[(0,(0,0),n-1,(0,0))])
    print(json.dumps(dict(stats),sort_keys=True))

