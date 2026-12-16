"""Index references in the retained Lean export for a read-only performance diagnostic.

Only names, expression indices and declaration edges are read. These files
are not a substitute for Lean's kernel. No indices enter the comparator.
"""
from array import array
import json
import sys
from pathlib import Path

def index(src, dest):
    v = array('i')
    seen = array('I')
    ni = 0
    ndecs = 0
    gen = 0

    def refs(i):
        nonlocal gen
        gen += 1
        result = {}
        work = [i + 1]
        while work:
            q = work.pop()
            if q < 0:
                result[-q] = None
                continue
            j = q - 1
            if seen[j] == gen:
                continue
            seen[j] = gen
            p = 3 * j
            if v[p+2]:
                work.append(v[p+2])
            if v[p+1]:
                work.append(v[p+1])
            if v[p]:
                work.append(v[p])
        return ' '.join(map(str,result))

    with open(src,'rb') as source, open(dest,'x') as out:
        def decl(kind, body):
            nonlocal ndecs
            ndecs += 1
            typ = refs(body['type'])
            if 'value' in body:
                val = refs(body['value'])
            elif kind == 'types':
                val = ' '.join(map(str,body['ctors']))
            elif kind == 'ctors':
                val = str(body['name'])
            elif kind == 'recs':
                val = ' '.join(map(str,body['all']))
            else:
                val = ''
            safe = 'u' if body.get('isUnsafe') or body.get('safety','safe') != 'safe' else 'd'
            out.write(f"{safe}{body['name']}\t{kind}\t{typ}\t{val}\n")
        for raw in source:
            data = json.loads(raw)
            if 'ie' in data:
                assert len(seen) == data['ie']
                a=b=c=0
                if 'app' in data:
                    t = data['app']
                    a, b = t['fn']+1, t['arg']+1
                elif 'const' in data:
                    a = -data['const']['name']
                elif 'forallE' in data or 'lam' in data:
                    t = data.get('forallE') or data['lam']
                    a,b=t['type']+1,t['body']+1
                elif 'letE' in data:
                    t=data['letE']
                    a,b,c=t['type']+1,t['value']+1,t['body']+1
                elif 'proj' in data:
                    t = data['proj']
                    a,b=-t['typeName'], t['struct']+1
                elif 'mdata' in data:
                    a = data['mdata']['expr']+1
                else:
                    assert set(data).intersection(('sort','bvar','natVal','strVal')),data
                v.extend((a,b,c))
                seen.append(0)
                if len(seen) % 5000000==0:
                    print(len(seen), 'expressions', ndecs,'declarations', flush=True)
            elif 'in' in data:
                ni+=1
                assert ni==data['in']
                if 'num' in data:
                    n=data['num']
                    out.write(f"n{n['pre']}\t{n['i']}\n")
                else:
                    n=data['str']
                    assert '\t' not in n['str'] and '\n' not in n['str']
                    out.write(f"s{n['pre']}\t{n['str']}\n")
            elif 'inductive' in data:
                for k in ('types','ctors','recs'):
                    for item in data['inductive'][k]:
                        decl(k,item)
            elif 'il' not in data and 'meta' not in data:
                [k] = data
                assert k in ('axiom','thm','quot','opaque','def'), k
                decl(k,data[k])
        print(len(seen),'expressions',ni,'names',ndecs,'declarations')

if __name__=='__main__':
    index(Path(sys.argv[1]),Path(sys.argv[2]))
