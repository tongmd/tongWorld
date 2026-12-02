from itertools import combinations, product
from fractions import Fraction
from collections import Counter
from pathlib import Path
import json

def cyclic_count(parent,bias):
    seen=set(); cycles=[]
    for start in range(len(parent)):
        local={}; walk=[]; v=start
        while v is not None and v not in seen and v not in local:
            local[v]=len(walk); walk.append(v); v=parent[v]
        if v is not None and v in local:
            cyc=walk[local[v]:]
            cycles.append(cyc)
        seen.update(walk)
    return sum(sum(bias[v] for v in c)%2 for c in cycles)

results={}
for n in (3,4):
    pairs=list(combinations(range(n),2)); states=list(product((0,1),repeat=n))
    totals=Counter(); ordered=0; mismatches=0; number_trials=(2*n)**n
    examples=[]
    for bits in product((0,1),repeat=len(pairs)):
        edges=set((a,b) if bit else (b,a) for (a,b),bit in zip(pairs,bits))
        triangles=sum((a,b) in edges and (b,c) in edges and (c,a) in edges or
                      (b,a) in edges and (c,b) in edges and (a,c) in edges
                      for a,b,c in combinations(range(n),3))
        ordered += triangles==0
        cost_hist=Counter()
        for trial in product(range(2*n),repeat=n):
            slots=[t//2 for t in trial]; bias=[t%2 for t in trial]
            parent=[slots[v] if (slots[v],v) in edges else None for v in range(n)]
            # An assignment can be repaired exactly by clamping every violated
            # equation to that assignment. Conversely every unchanged equation
            # must be satisfied, so min violations equals min over all clamps.
            minimum=min(sum(state[v] != (bias[v] if parent[v] is None
                            else state[parent[v]]^bias[v]) for v in range(n))
                        for state in states)
            expected=cyclic_count(parent,bias)
            mismatches += minimum != expected
            cost_hist[minimum]+=1
        p=Fraction(cost_hist[0],number_trials)
        totals[str(p)]+=1
        if not triangles and p!=1: raise AssertionError('ordered failure')
        if triangles and p>1-Fraction(1,2*n**3): raise AssertionError('sharp gap failure')
        examples.append({'bits':bits,'triangles':triangles,'cost_histogram':dict(cost_hist),'p_budget_zero':str(p)})
    results[str(n)]={'worlds':2**len(pairs),'tasks_per_world':number_trials,
       'ordered_worlds':ordered,'success_probability_histogram':dict(totals),
       'minimum_vs_odd_cycle_mismatches':mismatches,'examples':examples}
Path(__file__).with_name('exact-enumeration-results.json').write_text(json.dumps(results,indent=2)+'\n')
print(json.dumps({n:{k:v for k,v in r.items() if k!='examples'} for n,r in results.items()},indent=2))
