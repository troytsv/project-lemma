// Enumerate clean and positive-cost singleton masks in separate layers.
// The marked modes read the exhaustive five-line catalogue or its colored quotient.
import { cpuUsage } from 'node:process';
import fs from 'node:fs';
const n=Number(process.argv[2] ?? 25);
const only=Number(process.argv[3] ?? 0);
const exact=process.argv.includes('--complete');
const lowOnly=process.argv.includes('--low-only');
const pc=new Uint8Array(1<<15);
for(let i=1;i<pc.length;i++) pc[i]=pc[i>>1]+(i&1);
const labels=[[0,1,2,3],[0,4,5,6],[0,7,8,9],[0,10,11,12]];
const cores=[labels,[[0,1,4,5],[0,2,6,7],[0,3,8,9],[1,2,3,10]],
  [[0,1,2,6],[0,3,4,7],[1,3,5,8],[2,4,5,9]]];
function check(core,marks=[]) {
  const clean=[],positive=[];
  const d=core.length;
  let nodes=0; let leaves=0; let lowSets=0; let highTests=0;
  const target=n-2*d-marks.length;
  const lows=[...core,...core,...marks];
  const protect=core.concat(marks);
  const rooms=protect.map(t=>8-lows.reduce((a,m)=>a+pc[t&m]-1,0));
  let found=null;
  const coords=Array.from({length:15},(_,j)=>1<<j);
  const fives=[];
  for(let m=1;m<pc.length;m++)if(pc[m]===5)fives.push(m);
  function extendsToHighPoints(){
    const degrees=coords.map(bit=>lows.filter(m=>m&bit).length);
    if(degrees.some(k=>k>12))return false;
    for(let i=0;i<protect.length;i++){
      const a=protect[i];
      const neighbors=protect.filter(b=>pc[a&b]===3);
      if(neighbors.length>1)return false;
      for(const b of neighbors){
        const left=a&~b,right=b&~a,cap=core.includes(a)||core.includes(b)?2:4;
        if(degrees[Math.log2(left)]>cap || degrees[Math.log2(right)]>cap ||
           lows.some(m=>(m&left)&&(m&right)))return false;
      }
    }
    if(lowOnly)return true;
    highTests++;
    const allowed=fives.filter(m=>protect.every((t,i)=>pc[m&t]>=1&&pc[m&t]<=1+rooms[i]) &&
      coords.every((bit,i)=>!(bit&m)||degrees[i]<12));
    if(!allowed.length)return false;
    if(protect.some((t,i)=>rooms[i]>0 && !allowed.some(m=>pc[m&t]>1)))return false;
    return coords.every((bit,i)=>(degrees[i]===12||allowed.some(m=>m&bit)) &&
               allowed.some(m=>!(m&bit)));
  }
  function admissible(m) {
    let own=5;
    for(let i=0;i<protect.length;i++) {
      const e=pc[m&protect[i]]-1;
      if(e<0 || e>rooms[i]) return false;
      own-=(i<d?2:1)*e;
    }
    return own>=0;
  }
  function push(m) {
    let own=5;
    for(let i=0;i<protect.length;i++) {
      const e=pc[m&protect[i]]-1;
      rooms[i]-=e;own-=(i<d?2:1)*e;
    }
    protect.push(m);rooms.push(own);lows.push(m);
  }
  function pop(m) {
    lows.pop();rooms.pop();protect.pop();
    for(let i=0;i<protect.length;i++)rooms[i]+=pc[m&protect[i]]-1;
  }
  function walk(list,k,cleanPhase) {
    nodes++;
    if(k===0) {
      if(!cleanPhase) {
        lowSets++;
        if((exact||lowOnly)&&!extendsToHighPoints())return false;
        found=[...lows];return true;
      }
      leaves++;
      const need=n-lows.length;
      const pool=positive.filter(m=>admissible(m) &&
          core.reduce((sum,t)=>sum+pc[m&t]-1,0)<=2*d+1-need);
      return walk(pool,need,false);
    }
    if(k>2 && list.length<3*k){
      for(let j=core.length;j<protect.length;j++)if(rooms[j]<k-1){
        let available=rooms[j];
        for(const m of list)available+=pc[m&protect[j]]===1;
        if(available<k)return false;
      }
    }
    for(let i=0;i+k<=list.length;i++) {
      const m=list[i];
      push(m);
      const next=[];
      if(k>1)for(let j=i+1;j<list.length;j++)if(admissible(list[j]))next.push(list[j]);
      const hit=next.length>=k-1 && walk(next,k-1,cleanPhase);
      pop(m);
      if(hit)return true;
    }
    return false;
  }
  const counts=[];
  for(let m=1;m<pc.length;m++)if(pc[m]===4&&!protect.includes(m)&&admissible(m)){
    const cost=core.reduce((s,t)=>s+pc[m&t]-1,0);
    (cost===0?clean:positive).push(m);
  }
  for(let z=Math.max(0,target-2*d);z<=target;z++) {
    const before=leaves;
    if(walk(clean,z,true))break;
    counts.push([z,leaves-before]);
    if(leaves===before)break;
  }
  return {nodes,counts,lowSets,highTests,found};
}
if(!Number.isInteger(n)||n<20||n>26)throw Error('population out of range');
if(!Number.isInteger(only)||only<0)throw Error('invalid case selector');
if(exact && n!==20)throw Error('rank-five completion needs precisely twenty low points');
const marked=process.argv.find(a=>a.startsWith('--d='));
if(process.argv.includes('--two-catalogue')){
  const cases=JSON.parse(fs.readFileSync(new URL('two-catalogue.json',import.meta.url)));
  if(!cases.length||only>cases.length)throw Error('no two-core cases selected');
  for(const [i,{core,marks}] of cases.entries()){
    if(only && i+1!==only)continue;
    if([...core,...marks].reduce((a,b)=>a^b,0)===0){
      console.log(JSON.stringify({case:i+1,reason:'five-type parity'}));continue;
    }
    const started=cpuUsage();
    const out=check(core,marks),cpu=cpuUsage(started);
    console.log(JSON.stringify({case:i+1,...out,cpuSeconds:(cpu.user+cpu.system)/1e6}));
    if(out.found)throw Error('support survived');
  }
}else if(marked){
  const d=Number(marked.slice(4));
  if(!/^--d=[0-5]$/.test(marked))throw Error('invalid number of marked doubles');
  const catalogue=JSON.parse(fs.readFileSync(new URL('../checkpoint2/enumeration/five_line_representatives.json',import.meta.url)));
  if(!catalogue.length||only>catalogue.length)throw Error('no marked cases selected');
  for(const [i,lines] of catalogue.entries()){
    if(only && i+1!==only)continue;
    const stats={cases:0,nodes:0,lowSets:0,highTests:0};
    const started=cpuUsage();
    for(let mask=0;mask<32;mask++)if(pc[mask]===d){
      const core=lines.filter((_,j)=>(mask>>j)&1),marks=lines.filter((_,j)=>!((mask>>j)&1));
      const out=check(core,marks);
      if(out.found)throw Error('remaining case '+JSON.stringify({core,marks,low:out.found}));
      stats.cases++;stats.nodes+=out.nodes;stats.lowSets+=out.lowSets;stats.highTests+=out.highTests;
    }
    if(!stats.cases)throw Error('no markings in catalogue row');
    const cpu=cpuUsage(started);
    console.log(JSON.stringify({n,d,catalogueRow:i+1,...stats,cpu:(cpu.user+cpu.system)/1e6}));
  }
}else {
  if(only>cores.length)throw Error('no four-core cases selected');
  for(const [idx,lines] of cores.entries()){
    if(only && only!==idx+1)continue;
    const started=cpuUsage();
    const out=check(lines.map(row=>row.reduce((a,b)=>a+(1<<b),0)));
    const cpu=cpuUsage(started);
    console.log(JSON.stringify({row:idx+1,n,...out,cpuSeconds:(cpu.user+cpu.system)/1e6}));
    if((exact||lowOnly)&&out.found)throw Error('support survived');
  }
}
