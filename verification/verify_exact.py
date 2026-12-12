"""Integer-only independent checks. Not a proof of the asymptotic claim.

1. Unreduced preferences: construct the full output instance for K3, replay
   a perfect matching, scan every acceptable pair, and detect an injected
   misallocation. Nonedges are checked at the type level; names do not add edges.
2. Reduced channel checks: exhaustively compare a source clique oracle to
   the exact induced compatibility relation on all labelled graphs up to n=4.
3. Check that adding a disjoint edge preserves the answer for k >= 3.
The separate SAT audit checks raw instances without selector elimination.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
import json

if not __debug__:
    raise SystemExit("Run without -O or PYTHONOPTIMIZE.")

stats = Counter()


def edges(n):
    return list(combinations(range(n), 2))


def adjacent(E, x, y):
    return (min(x,y),max(x,y)) in E


def decode(E, i, j, p):
    a, b, _ = p
    if i == j:
        return a, a
    return (a,b) if adjacent(E,a,b) else min(E)


def source(n,E,k):
    return any(all(e in E for e in combinations(v,2))
               for v in combinations(range(n),k))


def channel_test(n,E):
    # Projection of four actual comparisons for one off-diagonal group.
    # Compute counts from the names, not from a comparison of the labels.
    opts = list(product(range(n),range(n),range(2)))
    named = {}
    for endpoint, sign, role in product(range(2), repeat=3):
        counts = Counter()
        for p in opts:
            label = p[0] if role else decode(E,0,1,p)[endpoint]
            for _ in range(n + label if sign == role else 2*n - label):
                counts[p] += 1
        named[endpoint,sign,role] = counts
    possible=set()
    for p in opts:
        allowed = []
        for endpoint in range(2):
            allowed.append([a for a in range(n) if all(
                named[endpoint,sign,0][p]+named[endpoint,sign,1][(a,0,0)] >= 3*n
                for sign in range(2))])
        possible.update(product(*allowed))
    assert possible == {(a,b) for a,b in product(range(n), repeat=2)
                        if adjacent(E,a,b)}
    return possible


def graph_tests():
    for n in range(5):
        all_edges=edges(n)
        for mask in range(1<<len(all_edges)):
            E={e for b,e in enumerate(all_edges) if mask>>b&1}
            stats["labelled_graphs"]+=1
            augmented=E|{(n,n+1)}
            for k in range(3,6):
                assert source(n,E,k)==source(n+2,augmented,k)
                stats["padding_checks"]+=1
            if not E:
                continue
            ok=channel_test(n,E)
            for k in range(1,6):
                ans=False
                for v in product(range(n),repeat=k):
                    stats["diagonal_vectors"]+=1
                    if all((v[i],v[j]) in ok for i,j in product(range(k),repeat=2) if i!=j):
                        ans=True
                assert ans==source(n,E,k)
                stats["compressed_graph_cases"]+=1


def full_instance():
    n=k=3
    E=set(edges(n))
    opts=list(product(range(n),range(n),range(2)))
    choice={(i,j):(i,j,0) for i,j in product(range(k),repeat=2)}
    mt,wt,exc,mb,wb={},{},{},{},{}
    men=defaultdict(list);women=defaultdict(list)
    def put(table,classes,t,count):
        assert count>0 and t not in classes
        ids=list(range(len(table),len(table)+count))
        classes[t]=ids
        table.update((u,t) for u in ids)
        return ids
    # Record the exact type rankings before any demotions.
    assigned={}
    selector={}
    for i,p in choice.items():
        U,B,H=('selector',i),('privateLow',i),('privateHigh',i)
        sel=put(mt,men,U,len(opts))
        selector[i]=dict(zip(opts,sel,strict=True))
        low,=put(wt,women,B,1)
        high=put(wt,women,H,len(opts)-1)
        mb[U]={B:1,H:3};wb[H]={U:2};wb[B]={U:2}
        chosen=selector[i][p]
        assigned[chosen]=low
        assigned.update(zip([x for x in sel if x!=chosen],high,strict=True))
    inject=None
    for i,j,e,sign in product(range(k),range(k),range(2),range(2)):
        c=(i,j,e,sign)
        L,H=('slotLow',c),('slotHigh',c)
        mb[L]={};mb[H]={}
        eligible=[];rest=[]
        for r in range(2):
            a=(i,j)[e]
            idx=(a,a) if r else (i,j)
            U=('selector',idx)
            T=('test',c,r)
            wb[T]={L:2,U:3,H:4};mb[U][T]=2;mb[L][T]=mb[H][T]=1
            named=[]
            for p in opts:
                value=p[0] if r else decode(E,i,j,p)[e]
                named.extend([selector[idx][p]]*(n+value if sign==r else 2*n-value))
            people=put(wt,women,T,len(named))
            for y,x in zip(people,named,strict=True):
                exc[y]=x
                (eligible if x==selector[idx][choice[idx]] else rest).append(y)
        assert len(eligible)==3*n
        lo=put(mt,men,L,3*n)
        hi=put(mt,men,H,len(rest))
        assigned.update(zip(lo,eligible,strict=True))
        assigned.update(zip(hi,rest,strict=True))
        if inject is None:
            inject=(lo[0],hi[0])
    assert len(mt)==len(wt)<=k*k*(2*n*n+32*n**3)
    assert len(men)+len(women)==19*k*k
    assert set(men)==set(mb) and set(women)==set(wb)
    for u,t in product(men,women):
        assert (t in mb[u])==(u in wb[t])
    for y,x in exc.items():
        base=wb[wt[y]]
        assert base[mt[x]]==3 and min(base.values())>1
    def wr(x,y):
        return 1 if exc.get(y)==x else wb[wt[y]][mt[x]]
    def scan(matching):
        assert set(matching)==set(mt) and set(matching.values())==set(wt)
        inv={y:x for x,y in matching.items()}
        blocks=0
        for x,u in mt.items():
            current=mb[u][wt[matching[x]]]
            assert current>0 and wr(x,matching[x])>0
            for t,rank in mb[u].items():
                for y in women[t]:
                    stats["acceptable_pairs_scanned"]+=1
                    if current<rank and wr(inv[y],y)<wr(x,y):
                        blocks+=1
        return blocks
    assert scan(assigned)==0
    a,b=inject
    assigned[a],assigned[b]=assigned[b],assigned[a]
    assert scan(assigned)>0
    stats["full_market_agents_each_side"]=len(mt)
    stats["full_market_types"]=len(men)+len(women)
    stats["actual_demotions"]=len(exc)
    stats["strictly_blocked_perturbations"]=1


if __name__=="__main__":
    graph_tests()
    full_instance()
    print(json.dumps(dict(stats),sort_keys=True))

