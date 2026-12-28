"""Final eligibility of a supplied measure in the trial."""
def decide(answers, ready=True, required=(), results=None):
    results={} if results is None else results
    if not ready: return 'premise-gap'
    if not answers: return 'no-answer'
    for answer in answers:
        if answer!='Proved': return answer
    if set(required)!=results.keys(): return 'missing-boundary'
    if not all(results.values()): return 'boundary-failure'
    return 'confirmed'

def transfers(graph):
    for i,(_,name,_,actuals,calls,trace) in graph.items():
        assert trace
        for n,target in enumerate(actuals):
            if target in graph:
                yield ('bind',name,str(n),graph[target][1])
        for part in trace[-1]:
            if part.startswith('B'):
                for e in part.split('=')[1].split('/')[0].split(','):
                    if not e or e in ('a','j'): continue
                    target,_,formal,_,site,_=e.split(':')
                    j=int(target[1:])
                    if j in graph:
                        yield ('formal' if formal=='1' else 'call',name,site,graph[j][1])
