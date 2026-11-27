# Compare normcheck outputs: original environment vs replayed environment.
# Usage: compare.py old.ndjson new.ndjson [max-examples]
import json,sys
def load(p): return {tuple(map(str,json.loads(l)['n'])):json.loads(l) for l in open(p)}
a,b=load(sys.argv[1]),load(sys.argv[2])
same=diff=err=0; st={'instArgs':0,'replaced':0,'same':0,'notDefEq':0,'synthFail':0}; stb=dict(st)
ex=[]
for k in a:
    x,y=a[k],b.get(k)
    if not y or not x['ok'] or not y['ok']:
        err+=1; ex.append(('ERR','.'.join(k),x.get('err','')[:150],(y or {}).get('err','')[:150])); continue
    for s in st: st[s]+=x['stats'][s]; stb[s]+=y['stats'][s]
    if x['l1']==y['l1']: same+=1
    else: diff+=1; ex.append(('DIFF','.'.join(k),x['stats'],y['stats']))
print(f"names={len(a)} same={same} diff={diff} err={err}")
print("old stats",st); print("new stats",stb)
for e in ex[:int(sys.argv[3]) if len(sys.argv)>3 else 8]: print(e)
