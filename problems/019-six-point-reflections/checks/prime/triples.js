// Independent complete six-point search. No five-subset catalogue is used.
'use strict';

const assert = require('node:assert/strict');

const INTEGER_CONTROLS = [
  [0,1,3,7,9,12], [0,1,4,6,9,10], [0,2,3,7,8,10], [0,2,5,6,9,11],
];
const cutoff = 26;

function isPrime(n) {
  if (n < 2) return false;
  for (let d = 2; d*d <= n; d++) if (n % d === 0) return false;
  return true;
}

function choose(n, k) {
  if (k < 0 || k > n) return 0;
  let count = 1;
  for (let i = 1; i <= k; i++) count = (count * (n-i+1)) / i;
  return count;
}

function lex(a,b) {
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return a[i]-b[i];
  return 0;
}

function field(p) {
  const mod = z => ((z % p) + p) % p;
  const inv = new Uint8Array(p);
  for (let x = 1; x < p; x++) {
    for (let y = 1; y < p; y++) if ((x*y) % p === 1) inv[x] = y;
  }
  const third = new Uint8Array(p);
  for (let t = 2; t < p; t++) {
    const pts = [0,1,t];
    let best = p;
    for (let i = 0; i < 3; i++) {
      for (let j = 0; j < 3; j++) {
        if (i !== j) best = Math.min(best, mod((pts[3-i-j]-pts[i])*inv[mod(pts[j]-pts[i])]));
      }
    }
    third[t] = best;
  }
  // score(i,j,k), for i<j<k, is the smallest possible third residue of that triple.
  const score = new Uint8Array(p*p*p);
  for (let i = 0; i < p-2; i++) {
    for (let j = i+1; j < p-1; j++) {
      const row = (i*p+j)*p;
      const d = inv[j-i];
      for (let k = j+1; k < p; k++) score[row+k] = third[((k-i)*d) % p];
    }
  }
  const reflect = new Uint8Array(p*p);
  for (let i = 0; i < p; i++) {
    for (let j = 0; j < p; j++) reflect[i*p+j] = mod(2*i-j);
  }
  return {p, mod, inv, third, score, reflect};
}

function physical(points, {p, mod, inv}) {
  assert.equal(points.length, 6);
  const members = new Set(points);
  if (members.size !== 6) return {free: false, reflections: []};
  let free = true;
  for (let i = 0; i < 6; i++) {
    for (let j = i+1; j < 6; j++) {
      if (members.has(((points[i]+points[j])*inv[2]) % p)) free = false;
    }
  }
  const outputs = new Set();
  for (const a of points) for (const b of points) outputs.add(mod(2*a-b));
  return {free, reflections: [...outputs].sort((a,b) => a-b)};
}

function canonical(points, {mod, inv}) {
  let best = null;
  for (const a of points) {
    for (const b of points) {
      if (a === b) continue;
      const d = inv[mod(b-a)];
      const key = points.map(x => mod(d*(x-a))).sort((x,y) => x-y);
      if (!best || lex(key,best) < 0) best = key;
    }
  }
  return best;
}

function affineMass(key, {p}) {
  const members = new Set(key);
  let stabilizer = 0;
  for (let d = 1; d < p; d++) {
    for (let t = 0; t < p; t++) {
      if (key.every(x => members.has((d*x+t) % p))) stabilizer++;
    }
  }
  assert.equal(p*(p-1) % stabilizer, 0);
  assert.equal(30 % stabilizer, 0);
  return {stabilizer, mass: p*(p-1)/stabilizer, normalizedMass: 30/stabilizer};
}

function accumulator(data) {
  const {p, reflect} = data;
  const stamps = new Uint32Array(p);
  let stamp = 0;
  const byKey = new Map();
  let testCount = 0;
  let passCount = 0;
  const points = [0,1,0,0,0,0];

  function evaluate(t,a,b,c, scoreCanonical) {
    points[2] = t; points[3] = a; points[4] = b; points[5] = c;
    stamp++; testCount++;
    let count = 6;
    for (let i = 0; i < 6; i++) stamps[points[i]] = stamp;
    for (let i = 0; i < 6; i++) {
      const row = points[i]*p;
      for (let j = 0; j < 6; j++) {
        if (i === j) continue;
        const value = reflect[row+points[j]];
        if (stamps[value] === stamp) continue;
        stamps[value] = stamp;
        if (++count > cutoff) return;
      }
    }
    passCount++;
    const key = canonical(points, data);
    if (scoreCanonical) assert.equal(key[2], t);
    const code = key.join(',');
    const known = byKey.get(code);
    if (known) {
      assert.equal(known.reflectionSize, count);
      known.visitedRepresentatives++;
    } else {
      const direct = physical(key, data);
      assert(direct.free);
      assert.equal(count, direct.reflections.length);
      byKey.set(code, {key, reflectionSize: count, ...affineMass(key, data), visitedRepresentatives: 1});
    }
  }

  function finish(full) {
    const orbits = [...byKey.values()].sort((a,b) => lex(a.key,b.key));
    const rangeHistogram = {};
    for (const item of orbits) {
      if (full) assert.equal(item.visitedRepresentatives, item.normalizedMass);
      else assert(item.visitedRepresentatives <= item.normalizedMass);
      const bucket = rangeHistogram[item.reflectionSize] ??= {orbits: 0, physical: 0, normalized: 0};
      bucket.orbits++;
      bucket.physical += item.mass;
      bucket.normalized += item.normalizedMass;
    }
    const minimum = orbits.length ? Math.min(...orbits.map(o => o.reflectionSize)) : null;
    return {progressionFreeVisited: testCount, passedCutoffVisited: passCount, minimum,
      equality: orbits.filter(o => o.reflectionSize === minimum), rangeHistogram, orbits};
  }
  return {evaluate, finish};
}

function direct(data, acc) {
  const {p, score} = data;
  const square = p*p;
  let anchors = 0;
  for (let t = 2; t < p-3; t++) {
    for (let a = t+1; a < p-2; a++) {
      for (let b = a+1; b < p-1; b++) {
        for (let c = b+1; c < p; c++) {
          anchors++;
          const x = [0,1,t,a,b,c];
          let free = true;
          // Check the defining modular-midpoint equation on all triples, via the
          // independently certified normalization score 2 for a progression.
          for (let i = 0; i < 4 && free; i++) {
            for (let j = i+1; j < 5 && free; j++) {
              const row = x[i]*square+x[j]*p;
              for (let k = j+1; k < 6 && free; k++) if (score[row+x[k]] === 2) free = false;
            }
          }
          if (free) acc.evaluate(t,a,b,c,false);
        }
      }
    }
  }
  assert.equal(anchors, choose(p-2,4));
  return {mode: 'all normalized anchors', anchors, ...acc.finish(true)};
}

function byTriples(data, acc) {
  const {p, score, third} = data;
  const square = p*p;
  const roots = [];
  const linked = new Uint8Array(square);
  for (let t = 3; t < p-3; t++) {
    if (third[t] !== t) continue;
    roots.push(t);
    const tail = [];
    for (let v = t+1; v < p; v++) {
      if (score[p+v] >= t && score[t*p+v] >= t && score[square+t*p+v] >= t) tail.push(v);
    }
    const forward = Array.from({length:p}, () => []);
    linked.fill(0);
    for (let i = 0; i < tail.length-1; i++) {
      const a = tail[i];
      const offset = a*p;
      for (let j = i+1; j < tail.length; j++) {
        const b = tail[j];
        if (score[offset+b] < t || score[square+offset+b] < t || score[t*square+offset+b] < t) continue;
        forward[a].push(b);
        linked[offset+b] = 1;
      }
    }
    for (const a of tail) {
      const offset = a*p;
      for (const b of forward[a]) {
        const row = a*square+b*p;
        for (const c of forward[b]) {
          if (linked[offset+c] && score[row+c] >= t) acc.evaluate(t,a,b,c,true);
        }
      }
    }
  }
  return {mode: 'least triple normalization', roots, ...acc.finish(false)};
}

function run(p, algorithm) {
  const start = process.cpuUsage();
  if (p < 7) return {p, mode:'fewer than 6 residues', minimum:null, equality:[], rangeHistogram:{}, orbits:[]};
  const data = field(p);
  for (let t = 2; t < p; t++) {
    const b = data.inv[2];
    assert.equal(data.third[t] === 2, t === 2 || t === p-1 || t === b);
  }
  const result = (algorithm === 'direct' ? direct : byTriples)(data, accumulator(data));
  if (p >= 29) {
    // A physical witness ensures finding no class below the search cutoff could not mean vacuity.
    const upper = physical(INTEGER_CONTROLS[0], data);
    assert(upper.free && upper.reflections.length <= cutoff);
    assert(result.minimum !== null && result.minimum <= upper.reflections.length);
  }
  return {p, ...result, cpuSeconds: Object.values(process.cpuUsage(start)).reduce((a,b) => a+b)/1e6};
}

function comparable(packet) {
  return packet.orbits.map(({key,reflectionSize,stabilizer,mass,normalizedMass}) =>
    ({key,reflectionSize,stabilizer,mass,normalizedMass}));
}

function main() {
  const clock = process.hrtime.bigint();
  const cpu = process.cpuUsage();
  const requested = process.argv.slice(2).map(Number);
  const primes = requested.length ? requested : Array.from({length:242}, (_,i) => i).filter(isPrime);
  assert(primes.every(p => isPrime(p) && p <= 241));
  const rows = [];
  for (const p of primes) {
    const row = run(p, p <= 53 ? 'direct' : 'triples');
    if (p === 29 || p === 53) {
      const alt = run(p,'triples');
      assert.deepEqual(comparable(row), comparable(alt));
      row.secondCoverage = {mode:alt.mode, progressionFreeVisited:alt.progressionFreeVisited,
        passedCutoffVisited:alt.passedCutoffVisited, cpuSeconds:alt.cpuSeconds};
    }
    if (p === 29) {
      assert.equal(row.minimum,23);
      assert.deepEqual(row.equality.map(o => o.key),
        [[0,1,3,4,10,12],[0,1,3,4,10,23],[0,1,3,7,17,21],[0,1,3,7,19,21]]);
    }
    if (p === 241) {
      assert.equal(row.minimum,26);
      const data = field(p);
      assert.deepEqual(row.equality.map(o => o.key), INTEGER_CONTROLS.map(a => canonical(a,data)).sort(lex));
    }
    rows.push(row);
    process.stderr.write(`${p}: minimum=${row.minimum}, equality=${row.equality.length}, ` +
      `visited=${row.progressionFreeVisited ?? 0}, cpu=${row.cpuSeconds?.toFixed(4) ?? 0}\n`);
  }
  const elapsedSeconds = Number(process.hrtime.bigint()-clock)/1e9;
  const processCpuSeconds = Object.values(process.cpuUsage(cpu)).reduce((a,b) => a+b)/1e6;
  console.log(JSON.stringify({cutoff, elapsedSeconds, processCpuSeconds, rows},null,2));
}

main();
