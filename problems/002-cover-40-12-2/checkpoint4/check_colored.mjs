// Enumerate clean and positive-cost singleton masks in separate layers.
// The marked modes read the exhaustive five-line catalogue or its colored quotient.
import { cpuUsage } from 'node:process';
import fs from 'node:fs';
const totalStart=cpuUsage(); const capSeconds=Number(process.env.LEMMA_BUDGET || 60);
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
  function refine(cells,mask) {
    const next=[];
    for(const cell of cells){
      const inside=cell&mask, outside=cell&~mask;
      if(pc[inside]>1)next.push(inside);
      if(pc[outside]>1)next.push(outside);
    }
    return next;
  }
  let cells=protect.reduce(refine,[0x7fff]);
  const oldCells=[];
  let symPrunes=0;
  function canonical(m){
    for(const cell of cells){
      const inside=cell&m,outside=cell&~m;
      if(outside && inside>(outside&-outside)){symPrunes++;return false;}
    }
    return true;
  }
  const degrees=coords.map(bit=>lows.filter(m=>m&bit).length);
  const degreeLimit=coords.map(()=>12);
  const paired=protect.map(()=>false);
  const forbidden=[];
  const undo=[];
  const maskCoords=Array.from({length:1<<15},(_,m)=>pc[m]===4?
      Array.from({length:15},(_,i)=>i).filter(i=>m&(1<<i)):[]);
  let triplePrunes=0, loadPrunes=0;
  function respects(m) {
    for(const i of maskCoords[m]) if(degrees[i]>=degreeLimit[i]) { loadPrunes++; return false; }
    for(const pair of forbidden) if((m&pair)===pair) { triplePrunes++; return false; }
    return true;
  }
  const fives=[];
  for(let m=1;m<pc.length;m++)if(pc[m]===5)fives.push(m);
  function extendsToHighPoints(){
    function refine(cells,mask) {
    const next=[];
    for(const cell of cells){
      const inside=cell&mask, outside=cell&~mask;
      if(pc[inside]>1)next.push(inside);
      if(pc[outside]>1)next.push(outside);
    }
    return next;
  }
  let cells=protect.reduce(refine,[0x7fff]);
  const oldCells=[];
  let symPrunes=0;
  function canonical(m){
    for(const cell of cells){
      const inside=cell&m,outside=cell&~m;
      if(outside && inside>(outside&-outside)){symPrunes++;return false;}
    }
    return true;
  }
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
    if(!respects(m)) return false;
    let newPartner=-1;
    for(let i=0;i<protect.length;i++) {
      const e=pc[m&protect[i]]-1;
      if(e<0 || e>rooms[i]) return false;
      if(e===2) {
        if(paired[i] || newPartner!==-1) { triplePrunes++; return false; }
        newPartner=i;
        const a=m&~protect[i], b=protect[i]&~m, pair=a|b;
        const cap=i<d?2:4;
        if(degrees[Math.log2(a)]>=cap || degrees[Math.log2(b)]>cap ||
            lows.some(t=>(t&pair)===pair)) { triplePrunes++; return false; }
      }
      own-=(i<d?2:1)*e;
    }
    return own>=0;
  }
  function push(m) {
    let own=5, state=null;
    for(let i=0;i<protect.length;i++) {
      const e=pc[m&protect[i]]-1;
      rooms[i]-=e;own-=(i<d?2:1)*e;
      if(e===2){
        const a=m&~protect[i], b=protect[i]&~m, ai=Math.log2(a), bi=Math.log2(b), cap=i<d?2:4;
        state=[i,ai,bi,degreeLimit[ai],degreeLimit[bi]];
        paired[i]=true; forbidden.push(a|b);
        degreeLimit[ai]=Math.min(cap,degreeLimit[ai]);
        degreeLimit[bi]=Math.min(cap,degreeLimit[bi]);
      }
    }
    protect.push(m);rooms.push(own);lows.push(m);
    for(const i of maskCoords[m]) degrees[i]++;
    paired.push(state!==null); undo.push(state);
    oldCells.push(cells); cells=refine(cells,m);
  }
  function pop(m) {
    lows.pop();rooms.pop();protect.pop();
    for(const i of maskCoords[m]) degrees[i]--;
    paired.pop();
    cells=oldCells.pop();
    const state=undo.pop();
    if(state!==null){
      const [i,ai,bi,aCap,bCap]=state;
      paired[i]=false;
      degreeLimit[ai]=aCap;degreeLimit[bi]=bCap;forbidden.pop();
    }
    for(let i=0;i<protect.length;i++)rooms[i]+=pc[m&protect[i]]-1;
  }
  let colorPrunes=0;
  function chromaticUpperTooSmall(list,k) {
    const limits=protect.map((t,i)=>[t,rooms[i]]);
    const state=new Map(list.map(m=>{
      let own=5, unit=0, twice=0, hasTriple=false, nearFull=0;
      for(let i=0;i<limits.length;i++){
        const [t,r]=limits[i], e=pc[m&t]-1;
        own-=(i<d?2:1)*e;
        if(e && r<4) {
          unit|=1<<i;
          if(e===2 || r===1)twice|=1<<i;
        }
        if(e===2)hasTriple=true;
      }
      for(const i of maskCoords[m])if(degrees[i]+1===degreeLimit[i])nearFull|=1<<i;
      return [m,[own,unit,twice,hasTriple,nearFull]];
    }));
    function incompatible(m,t){
      const h=pc[m&t];
      if(!h)return true;
      const [ma,mb,mc,mt,mf]=state.get(m);
      const [ta,tb,tc,tt,tf]=state.get(t);
      if(h-1>ma || h-1>ta || (h===3 && (mt||tt)))return true;
      if(mf&tf)return true;
      if(!(mb&tb))return false;
      for(let i=0;i<limits.length;i++){
        const [q,r]=limits[i];
        if(pc[m&q]+pc[t&q]-2>r)return true;
      }
      return false;
    }
    const bins=[];
    for(const m of list){
      const bin=bins.find(b=>b.every(t=>incompatible(m,t)));
      if(bin)bin.push(m);
      else {
        bins.push([m]);
        if(bins.length>=k)return false;
      }
    }
    return true;
  }
  function walk(list,k,cleanPhase) {
    nodes++;
    if((nodes&16383)===0) {
      const used=cpuUsage(totalStart);
      if((used.user+used.system)>capSeconds*1e6) throw Error(JSON.stringify({timeout:nodes,triplePrunes,loadPrunes}));
    }
    if(k===0) {
      leaves++;
      return true;
    }
    if(k>2 && list.length<=Math.min(35,3*k) && chromaticUpperTooSmall(list,k)){
      colorPrunes++;return false;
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
      if(!canonical(m))continue;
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
  // Any feasible selection has at most four positive-cost rows.
  // A selection with at least ten clean rows has a ten-clean sub-selection.
  const cleanTen = walk(clean,10,true);
  if(cleanTen) throw Error("Found a ten-clean selection; this split needs refinement");
  const tenNodes=nodes;
  let positiveNodes=0, positiveLeaves=0;
  const unitPositive=positive.filter(m=>core.reduce((s,t)=>s+pc[m&t]-1,0)===1);
  function choosePositive(pool,cleanPool,k){
    positiveNodes++;
    if((positiveNodes&16383)===0) {
      const used=cpuUsage(totalStart);
      if((used.user+used.system)>capSeconds*1e6) throw Error(JSON.stringify({timeout:positiveNodes,nodes}));
    }
    if(cleanPool.length<9 || pool.length<k) return false;
    if(k===0){
      positiveLeaves++;
      return walk(cleanPool,9,true);
    }
    for(let i=0;i+k<=pool.length;i++){
      const m=pool[i];
      if(!canonical(m))continue;
      push(m);
      const next=pool.slice(i+1).filter(admissible);
      const newClean=cleanPool.filter(admissible);
      const found=choosePositive(next,newClean,k-1);
      pop(m);
      if(found)return true;
    }
    return false;
  }
  if(choosePositive(unitPositive,clean,4))throw Error("Found a 9-clean 4-positive selection");
  counts.push({tenNodes,positiveNodes,positiveLeaves,afterPositive:nodes-tenNodes});
  return {nodes,counts,lowSets,highTests,found,triplePrunes,loadPrunes,symPrunes,colorPrunes};
}
if(!Number.isInteger(n)||n<20||n>26)throw Error('population out of range');
if(!Number.isInteger(only)||only<0)throw Error('invalid case selector');
if(exact && n!==20)throw Error('rank-five completion needs precisely twenty low points');
const marked=process.argv.find(a=>a.startsWith('--d='));
if(process.argv.includes('--two-catalogue')){
  const cases=JSON.parse(fs.readFileSync(new URL('./two-catalogue.json',import.meta.url)));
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
