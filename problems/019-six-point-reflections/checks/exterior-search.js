// Exact enumeration of rational collision subspaces for six ordered points.
// Run with Node.js 24 or another current version: node exterior-search.js
// No coefficient here exceeds the exact range of a JavaScript integer.

'use strict';

const assert = require('node:assert/strict');
const start = process.hrtime.bigint();
const startCpu = process.cpuUsage();

const zero = [0, 0, 0, 0, 0];
const point = Array.from({length: 6}, (_, j) => zero.map((_, i) => +(i < j)));
const output = point.flatMap((a, j) => point.filter((_, k) => j !== k)
  .map(b => a.map((x, i) => 2*x - b[i])));

function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return Math.abs(a);
}

function primitive(row) {
  const divisor = row.reduce(gcd, 0);
  if (!divisor) return null;
  const signedDivisor = row.find(x => x) < 0 ? -divisor : divisor;
  return row.map(x => (x / signedDivisor) || 0);
}

const collision = [];
for (let i = 0; i < output.length; i++) {
  for (let j = i + 1; j < output.length; j++) {
    const row = primitive(output[i].map((x, k) => x - output[j][k]));
    assert(row);
    if (row.some(x => x < 0) && row.some(x => x > 0)) collision.push(row);
  }
}
assert.equal(collision.length, 115);
assert.equal(new Set(collision.map(row => row.join(','))).size, collision.length);

const forbidden = zero.map((_, i) => zero.map((_, j) => +(i === j)));
for (let a = 0; a < 6; a++) {
  for (let b = a + 1; b < 6; b++) {
    for (let c = b + 1; c < 6; c++) {
      forbidden.push(point[b].map((x, i) => 2*x - point[a][i] - point[c][i]));
    }
  }
}

function wedge2(a, b) {
  return [a[0]*b[1]-a[1]*b[0], a[0]*b[2]-a[2]*b[0], a[0]*b[3]-a[3]*b[0],
    a[0]*b[4]-a[4]*b[0], a[1]*b[2]-a[2]*b[1], a[1]*b[3]-a[3]*b[1],
    a[1]*b[4]-a[4]*b[1], a[2]*b[3]-a[3]*b[2], a[2]*b[4]-a[4]*b[2],
    a[3]*b[4]-a[4]*b[3]];
}

function wedge3(w, v) {
  const [w01,w02,w03,w04,w12,w13,w14,w23,w24,w34] = w;
  const [v0,v1,v2,v3,v4] = v;
  return [w01*v2-w02*v1+w12*v0, w01*v3-w03*v1+w13*v0,
    w01*v4-w04*v1+w14*v0, w02*v3-w03*v2+w23*v0,
    w02*v4-w04*v2+w24*v0, w03*v4-w04*v3+w34*v0,
    w12*v3-w13*v2+w23*v1, w12*v4-w14*v2+w24*v1,
    w13*v4-w14*v3+w34*v1, w23*v4-w24*v3+w34*v2];
}

function normal(w, v) {
  const [w012,w013,w014,w023,w024,w034,w123,w124,w134,w234] = w;
  const [v0,v1,v2,v3,v4] = v;
  return [w123*v4-w124*v3+w134*v2-w234*v1,
    -w023*v4+w024*v3-w034*v2+w234*v0,
    w013*v4-w014*v3+w034*v1-w134*v0,
    -w012*v4+w014*v2-w024*v1+w124*v0,
    w012*v3-w013*v2+w023*v1-w123*v0];
}

function vanishes(wedge) {
  return wedge.every(x => x === 0);
}

function dot(a, b) {
  return a.reduce((sum, x, i) => sum + x*b[i], 0);
}

const seen2 = new Set();
const seen3 = new Set();
const seen4 = new Set();
const winners = new Set();
const dist4 = new Map();
let valid2 = 0;
let valid3 = 0;
let valid4 = 0;
let maxHits2 = 0;
let maxHits3 = 0;
let maxPrimitiveDiameter = 0;
let totalBasis4 = 0;
let positiveBasis4 = 0;
let best = 36;

for (let i = 0; i < collision.length; i++) {
  for (let j = i + 1; j < collision.length; j++) {
    const w2 = primitive(wedge2(collision[i], collision[j]));
    assert(w2);
    const key2 = w2.join(',');
    if (seen2.has(key2)) continue;
    seen2.add(key2);
    const member2 = v => vanishes(wedge3(w2, v));
    if (forbidden.some(member2)) continue;
    valid2++;
    maxHits2 = Math.max(maxHits2, collision.filter(member2).length);

    for (let k = 0; k < collision.length; k++) {
      const w3 = primitive(wedge3(w2, collision[k]));
      if (!w3) continue;
      const key3 = w3.join(',');
      if (seen3.has(key3)) continue;
      seen3.add(key3);
      const member3 = v => vanishes(normal(w3, v));
      if (forbidden.some(member3)) continue;
      valid3++;
      maxHits3 = Math.max(maxHits3, collision.filter(member3).length);

      for (const v of collision) {
        totalBasis4++;
        const n = normal(w3, v);
        if (!n[0] || n.some(x => x*n[0] <= 0)) continue;
        positiveBasis4++;
        const gaps = primitive(n);
        const key4 = gaps.join(',');
        if (seen4.has(key4)) continue;
        seen4.add(key4);
        assert.equal(dot(v, gaps), 0);
        if (forbidden.some(row => dot(row, gaps) === 0)) continue;
        valid4++;
        const count = 6 + new Set(output.map(row => dot(row, gaps))).size;
        dist4.set(count, (dist4.get(count) || 0) + 1);
        const shape = [0];
        for (const gap of gaps) shape.push(shape.at(-1) + gap);
        maxPrimitiveDiameter = Math.max(maxPrimitiveDiameter, shape.at(-1));
        if (count < best) {
          best = count;
          winners.clear();
        }
        if (count === best) winners.add(shape.join(','));
      }
    }
  }
}

const report = {
  collisionRows: collision.length,
  generatedRankTwoSpans: seen2.size, validRankTwoSpans: valid2, maxHitsRankTwo: maxHits2,
  generatedRankThreeSpans: seen3.size, validRankThreeSpans: valid3, maxHitsRankThree: maxHits3,
  attemptedRankFourExtensions: totalBasis4, positiveRankFourExtensions: positiveBasis4,
  distinctRankFourPositiveRays: seen4.size, validRankFourPositiveRays: valid4, maxPrimitiveDiameter,
  rankFourSizeHistogram: [...dist4.entries()].sort((a, b) => a[0] - b[0]),
  minimum: best, winners: [...winners].sort(),
  elapsedSeconds: Number(process.hrtime.bigint() - start) / 1e9,
  processCpuSeconds: Object.values(process.cpuUsage(startCpu)).reduce((a, b) => a+b) / 1e6,
};
assert(maxHits2 < 36 - best);
assert(maxHits3 < 36 - best);
assert.equal(best, 26);
assert.deepEqual(report.winners, [
  '0,1,3,7,9,12',
  '0,1,4,6,9,10',
  '0,2,3,7,8,10',
  '0,2,5,6,9,11',
  '0,3,5,9,11,12',
]);
console.log(JSON.stringify(report, null, 2));
