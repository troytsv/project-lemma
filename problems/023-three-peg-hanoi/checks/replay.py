"""Replay with explicit stacks and remembered whole boards. No generator imports."""
from collections import Counter
from itertools import permutations
from pathlib import Path
from time import perf_counter,process_time
import json
import sys

HERE = Path(__file__).resolve().parent


def unique(items):
    assert len(dict(items)) == len(items)
    return dict(items)


def load(name):
    return json.loads((HERE/name).read_bytes(),object_pairs_hook=unique)


def opening(n):
    return (tuple(range(n,0,-1)),(),()),0,()


def terminal(s):
    board,last,_ = s
    return last != 0 and board.count(()) == 2


def moves(s,compel=True,allow_run=True):
    board,last,history = s
    if terminal(s):
        return {}
    all_moves, priority = {}, {}
    for i,j in permutations(range(3),2):
        if not board[i]:
            continue
        disk = board[i][-1]
        onto = board[j][-1] if board[j] else None
        if onto is not None and onto < disk:
            continue
        new = list(board)
        new[i] = new[i][:-1]
        new[j] = new[j]+(disk,)
        new = tuple(new)
        if disk == last and (not allow_run or new in history):
            continue
        prior = history+(board,) if disk==last else (board,)
        end = (new,disk,prior)
        # The two endpoints determine which exposed disk goes across.
        edge = ''.join(map(str,sorted([i+1,j+1])))
        assert edge not in all_moves
        all_moves[edge] = end
        if onto == disk+1:
            priority[edge] = end
    assert all_moves
    return priority if compel and priority else all_moves


def encode(s):
    board,last,history = s
    where = {d:i for i,stack in enumerate(board,1) for d in stack}
    mask = 0
    if last:
        places = [next(i for i,stack in enumerate(b) if last in stack) for b in history+(board,)]
        assert len(set(places))==len(places) and 2<=len(places)<=3
        mask = sum(2**i for i in places)
    return ''.join(str(where[i]) for i in range(1,len(where)+1))+'/'+str(last)+'/'+str(mask)


def physical(n,compel=True,allow_run=True):
    pending = [opening(n)]
    seen, graph = set(), {}
    for s in pending:
        if s in seen:
            continue
        seen.add(s)
        options = moves(s,compel,allow_run)
        pending.extend(options.values())
        key = encode(s)
        adj = sorted(map(encode,options.values()))
        assert key not in graph or graph[key]==adj
        graph[key] = adj
    return graph


def attractor(graph):
    # Synchronous rounds. Unmarked states have a non-losing continuation for
    # either player. No terminal or winning move can remain in the draw set.
    labels = {s:('L',0) for s,edges in graph.items() if not edges}
    k = 1
    while True:
        new = {}
        for s,edges in graph.items():
            if s in labels:
                continue
            child = [labels[t][0] if t in labels else '?' for t in edges]
            if 'L' in child:
                new[s] = ('W',k)
            elif all(x=='W' for x in child):
                new[s] = ('L',k)
        if not new:
            break
        labels.update(new)
        k += 1
    return {s:labels.get(s,('D',None)) for s in graph}


def check_labels(g,labels):
    assert set(labels)==set(g)
    for s,edges in g.items():
        v,d = labels[s]
        kids = [labels[t] for t in edges]
        if not kids:
            assert (v,d)==('L',0)
        elif v=='D':
            assert d is None and any(c=='D' for c,_ in kids) and all(c!='L' for c,_ in kids)
        elif v=='L':
            assert all(c=='W' for c,_ in kids)
            assert d==1+max(h for _,h in kids)
        else:
            assert v=='W' and any(c=='L' for c,_ in kids)
            assert d==1+min(h for c,h in kids if c=='L')


def printed_example():
    s = opening(3)
    for edge in ('12','23','12','23'):
        s = moves(s)[edge]
    assert encode(s)=='221/1/6' and set(moves(s))=={'12','13'}
    for edge in ('13','12','23'):
        s = moves(s)[edge]
    assert encode(s).startswith('133/') and set(moves(s))=={'13'}
    assert set(moves(s,compel=False))=={'12','13'}
    assert terminal(moves(s)['13'])


def branch(s,labels):
    # All first-player responses and one quickest winning second-player reply.
    if terminal(s):
        return ['']
    options = moves(s)
    if labels[encode(s)][0]=='W':
        best = min(e for e,t in options.items() if labels[encode(t)][0]=='L'
                   and labels[encode(t)][1]==labels[encode(s)][1]-1)
        options = {best:options[best]}
    return [f'{e} {tail}'.strip() for e,t in options.items() for tail in branch(t,labels)]


def verify():
    data = load('states.json')
    assert set(data)==set('12345')
    tables, report = {}, {}
    for n in range(1,7):
        g = physical(n)
        labels = attractor(g)
        check_labels(g,labels)
        tables[n] = labels
        if n<=5:
            assert data[str(n)]=={s:[*labels[s],v] for s,v in g.items()}
        start = labels[encode(opening(n))]
        assert start==[('W',1),('L',4),('L',10),('L',20),('D',None),('D',None)][n-1]
        report[str(n)]=dict(states=len(g),edges=sum(map(len,g.values())),start=list(start),
                            tally=dict(Counter(v for v,d in labels.values())))
        if n==3:
            printed_example()
            report['three_lines'] = sorted(branch(opening(n),labels))
            assert len(report['three_lines']) == 4
            assert sorted(len(line.split()) for line in report['three_lines']) == [8,8,10,10]
        if n==5:
            arrivals = {str(a)*4+str(b)+'/5/'+str(7-2**(a-1))
                        for a,b in permutations((1,2,3),2)}
            assert {s for s in g if s[6]=='5'} == arrivals
            edges = [(s,t) for s in g for t in g[s] if t in arrivals]
            assert len(edges)==12 and all(labels[s]==labels[t]==('D',None) for s,t in edges)
            report['arrivals'] = sorted(arrivals)
            for damaged in [encode(opening(5)),min(arrivals)]:
                try:
                    check_labels(g,dict(labels,**{damaged:('L',0)}))
                except AssertionError:
                    continue
                raise ValueError("changed draw label accepted")
        if n==6:
            # Test the proposed lifting rule on every reachable six-disk state.
            for s in g:
                pos,last,mask = s.split('/')
                if pos[4]==pos[5]:
                    code = pos[:5]+'/'+last+'/'+mask
                    assert labels[s]==tables[5][code]
                    assert sorted(t[:5]+t[6:] for t in g[s])==data['5'][code][2]
                else:
                    assert labels[s]==('D',None)
                    for t in g[s]:
                        if t[4]==t[5]:
                            assert t[:5]+t[6:] in report['arrivals']
    for name,compel,allow_run in [('run_only',False,True),('classic',False,False)]:
        g = physical(3,compel,allow_run)
        labels = attractor(g)
        check_labels(g,labels)
        report[name] = list(labels[encode(opening(3))])
    assert report['run_only']==['D',None] and report['classic']==['W',7]
    return report


if __name__=='__main__':
    if not __debug__:
        raise ValueError('assertions required')
    start,wall = process_time(),perf_counter()
    report = verify()
    print(json.dumps(report,indent=2))
    if len(sys.argv)>1:
        with Path(sys.argv[1]).open('xb') as f:
            f.write((json.dumps(report,indent=2)+'\n').encode())
    else:
        assert report==load('audit.json')
    print('CPU',round(process_time()-start,4),'wall',round(perf_counter()-wall,4))
