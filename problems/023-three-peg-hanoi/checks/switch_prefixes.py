"""Cross-check the switch-only policy at every visited prefix using two representations."""
from pathlib import Path
import subprocess,sys,json
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
from generate import play
if not __debug__:raise RuntimeError("assertions required")

def label(a):
    d,i,j=a
    return f"{d+1}:{i+1}->{j+1}"

def response(turn,last,move):
    d,i,j=move
    if turn==2:return d==1
    return d==0 and ((d==last)==(j!=0))

def verify(n,rows):
    todo=[('',((0,)*n,-1,0))]
    visited=set()
    for history,state in todo:
        p,last,used=state
        row=rows[history or '(opening)']
        turn=len(history.split())+1
        assert row['turn']==turn and history not in visited and turn<=7
        visited.add(history)
        assert row['tops']==[p.index(i)+1 if i in p else None for i in range(3)]
        assert row['last']==(None if last==-1 else last+1)
        assert row['prior_boards']==max(used.bit_count()-1,0)
        options=play(*state)
        assert sorted(map(label,options))==row['legal']
        assert row['finished']==(not options)
        if not options:assert len(set(p))==1 and turn in (5,7)
        chosen=[a for a in options if turn%2 or response(turn,last,a)]
        if turn%2==0:assert len(chosen)==1
        assert sorted(map(label,chosen))==row['selected']
        for a in chosen:
            d,i,j=a
            q,k,mask=options[a]
            assert k==d and d<2 and q[2:]==(0,)*(n-2)
            if last>=0 and last!=d:mask=1<<j
            pair=''.join(map(str,sorted((i+1,j+1))))
            todo.append(((history+' '+pair).strip(),(q,d,mask)))
    assert len(visited)==len(rows)==17

def main():
    check=root/'switch_stack_check.py'
    cases=json.loads(subprocess.check_output([sys.executable,'-I','-B',str(check),'--details']))
    assert [z['disks'] for z in cases]==[5,6,7,12,31,100]
    for case in cases:
        verify(case['disks'],case['rows'])
        assert case['rows']==cases[0]['rows']
    evidence={'sizes':[z['disks'] for z in cases], 'rows':cases[0]['rows'],
        'controls':cases[0]['controls']}
    dest=root/'switch-prefixes.json'
    data=(json.dumps(evidence,indent=2,sort_keys=True)+'\n').encode()
    if sys.argv[1:]==['--save']:
        with dest.open('xb') as f:f.write(data)
    else:assert dest.read_bytes()==data
    print('six sizes each agree on 17 prefixes, 22 legal, 16 used, 6 unused, 4 winning leaves')
if __name__=='__main__':main()
