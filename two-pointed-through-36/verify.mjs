import { readFileSync } from "node:fs";

function decode(text) {
 const alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const certs = [];
 let offset = 0;
 function integer() {
  let result = 0n;
  let place = 1n;
  while (offset < text.length) {
   const digit = alphabet.indexOf(text[offset++]);
   if (digit < 0) throw Error("invalid certificate digit");
   result += BigInt(digit % 32) * place;
   if (digit < 32) return result;
   place *= 32n;
  }
  throw Error("truncated certificate");
 }
 while (offset < text.length) {
  const mask = Number(integer());
  const termCount = Number(integer());
  const terms = Array.from({length: termCount}, () => [Number(integer()), integer(), integer()]);
  certs.push([mask, terms]);
 }
 return certs;
}


function* sequences(total,len,min=1){
 if(len===0){if(total===0)yield [];return;}
 for(let i=min;len*i+len*(len-1)/2<=total;i++)
  for(const r of sequences(total-i,len-1,i+1))yield [i,...r];
}
function census(genus){
 const records=[];
 for(let total=28;total<=genus;total++)for(const ordinary of sequences(total,7)){
  for(let a=0;2*a<=genus-total;a++)records.push([...ordinary,genus-total-a,a]);
 }
 for(let total=36;total<=genus;total++)for(const ordinary of sequences(total,8)){
  for(let a=0;2*a<=genus-total;a++)records.push([...ordinary,genus-total-a,a]);
 }
 if([...sequences(genus,9)].length)throw Error("census arity");
 return records;
}
function* rootedTriples(genus) {
 for (const flag of [0,1]) {
  for (let a=flag?0:1; a<=genus; a++) {
   for (let b=flag?1:a; b<=genus; b++) {
    for (let c=b; a+b+c<=genus; c++) yield [flag,a,b,c];
   }
  }
 }
}

function rootedRow(genus,flag,a,b,c) {
 const coefficients = new Int32Array(2*genus+1);
 for (const [mass,fixed,sign] of [[a,flag,1],[b,0,1],[c,0,1],[a+b+c,flag,1],[a+b,flag,-1],[a+c,flag,-1],[b+c,0,-1]]) {
  const index = fixed ? genus+mass : mass-1;
  coefficients[index] += sign;
 }
 return coefficients;
}

const coordinateMaps = new Map();
function rowTransport(sourceGenus, targetGenus, deltaB) {
 const cacheKey = [sourceGenus,targetGenus,deltaB].join();
 if (coordinateMaps.has(cacheKey)) return coordinateMaps.get(cacheKey);
 if (deltaB<0 || deltaB>targetGenus-sourceGenus) throw Error("invalid fixed-block mass difference");
 const index = new Map([...rootedTriples(targetGenus)].map((entry,i) => [entry.join(),i]));
 const mapping = [];
 for (const [flag,a,b,c] of rootedTriples(sourceGenus)) {
  const target = [flag,a+flag*deltaB,b,c];
  const rowNumber = index.get(target.join());
  if (rowNumber === undefined) throw Error("unmapped rooted F row");
  const from = rootedRow(sourceGenus,flag,a,b,c);
  const to = rootedRow(targetGenus,...target);
  const image = new Int32Array(to.length);
  for (let i=0; i<sourceGenus; i++) image[i] = from[i];
  for (let i=0; i<=sourceGenus; i++) image[targetGenus+i+deltaB] = from[sourceGenus+i];
  if (to.some((x,i) => x!==image[i])) throw Error("rooted F row substitution");
  mapping.push(rowNumber);
 }
 coordinateMaps.set(cacheKey,mapping);
 return mapping;
}

function transportCertificate(source, target, cert) {
 if (source.weights.length!==target.weights.length) throw Error("transport arity");
 const sameOrdinary = source.weights.slice(0,-2).every((x,i) => x===target.weights[i]);
 const deltaA = target.weights.at(-1)-source.weights.at(-1);
 const deltaB = target.weights.at(-2)-source.weights.at(-2);
 if (!sameOrdinary || deltaA<0 || deltaB<0 || deltaA+deltaB!==target.genus-source.genus ||
     source.scale!==target.scale || source.constraints.join()!==target.constraints.join() || JSON.stringify(source.mixture)!==JSON.stringify(target.mixture)) {
  throw Error("invalid transported certificate");
 }
 const map = rowTransport(source.genus,target.genus,deltaB);
 return cert.map(([mask,terms]) => [mask,terms.map(([row,p,q]) => {
  if (map[row]===undefined) throw Error("unknown source row");
  return [map[row],p,q];
 })]);
}

function replayPointedPair({weights,scale,constraints=[],mixture,extraRows=[],collectOnly=false},certs){
 const genus=weights.reduce((a,b)=>a+b,0), k=weights.length, all=(1<<k)-1, root=k-1, marked=k-2, width=2*genus+1;
 if(![9,10].includes(k)||weights.slice(0,k-2).some((a,i)=>a<=0||(i>0&&weights[i-1]>=a))||weights[root]>weights[marked])throw Error("invalid pointed list");
 const components=mixture??[{constraints,coefficient:1}];
 if(!components.length||components.some(x=>!Number.isSafeInteger(x.coefficient)||!x.coefficient))throw Error("invalid mixture coefficient");
 const orderBound=Array.from({length:k-1},(_,i)=>i+1).reduce((x,y)=>x*y,1);
 const abs=components.reduce((x,y)=>x+Math.abs(y.coefficient),0);
 if(!Number.isSafeInteger(abs*orderBound*4*(k*k+1)))throw Error("cyclic weight storage bound");
 const row=()=>new Float64Array(width);
 const ordinaryMass=Array.from({length:all+1},(_,s)=>weights.reduce((a,b,i)=>a+((s>>i&1)?b:0),0));
 function addTerm(vector,mask,coefficient) {
  if(mask&(1<<root))mask^=all;
  if(mask===0)return;
  const a=ordinaryMass[mask], b=(mask>>marked)&1, index=b?genus+a:a-1;
  if(index<0||index>=width)throw Error("coefficient index");
  vector[index]+=coefficient;
 }
 const edges=Array.from({length:k},(_,i)=>Array.from({length:k},(_,j)=>j>i?row():null));
 let orderCount=0;
 function collect(order,unused){
  if(unused){
   for(let m=unused;m;m&=m-1){const b=m&-m;order.push(31-Math.clz32(b));collect(order,unused^b);order.pop();}
   return;
  }
  function eligible(masks){
   for(const mask of masks){
    let t=0;
    for(let j=0;j<k;j++)t+=((mask>>order[j])^(mask>>order[(j+1)%k]))&1;
    if(t>4)return false;
   }
   return true;
  }
  const multiplicity=components.reduce((w,c)=>w+(eligible(c.constraints)?c.coefficient:0),0);
  if(!multiplicity)return;
  orderCount+=multiplicity;
  for(let left=0;left<k;left++){
   const i=order[left],a=1<<i;let internal=0;
   for(let right=left+1;right<k;right++){
    const j=order[right],b=1<<j,edge=edges[Math.min(i,j)][Math.max(i,j)];
    addTerm(edge,internal|a,multiplicity);addTerm(edge,internal|b,multiplicity);
    addTerm(edge,internal,-multiplicity);addTerm(edge,internal|a|b,-multiplicity);
    internal|=b;
   }
  }
 }
 collect([root],(1<<root)-1);
 if(2*orderCount!==scale)throw Error("scale");
 const fRows=Array.from(rootedTriples(genus), entry => rootedRow(genus,...entry));
 for(const r of extraRows){if(r.length!==width)throw Error("extra row width"); fRows.push(r);}
 const items=new Map(certs??[]);
 if(items.size!==(certs?.length??0))throw Error("duplicate cut");
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 let proper=0,singletons=0,terms=0;
 const residuals=new Map();
 for(let s=1;s<=((1<<root)-1);s++){
  const target=row();
  for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)if(((s>>i)^(s>>j))&1)
   for(let l=0;l<width;l++)target[l]+=edges[i][j][l];
  addTerm(target,s,-scale);
  if(!(s&(s-1))||s===((1<<root)-1)){
   if(items.has(s)||target.some(Boolean))throw Error("singleton equality");singletons++;continue;
  }
  if(collectOnly){residuals.set(s,target);proper++;continue;}
  const decom=items.get(s);if(!decom)throw Error("missing cut "+s);
  let d=1n;
  for(const [j,a,b] of decom){if(!fRows[j]||a<0n||b<=0n)throw Error("certificate term");d=d/gcd(d,b)*b;}
  const actual=Array(width).fill(0n);
  for(const [j,a,b] of decom){
   const c=a*(d/b), f=fRows[j];
   for(let l=0;l<width;l++)if(f[l])actual[l]+=BigInt(f[l])*c;
  }
  if(actual.some((q,l)=>q!==BigInt(target[l])*d))throw Error("coordinate mismatch "+s);
  terms+=decom.length;proper++;
 }
 if(collectOnly)return {residuals,proper,singletons,orderCount};
 if(items.size!==proper)throw Error("extra cut");
 return {weights,rows:fRows.length,proper,singletons,terms,orderCount};
}


function coverGraphData(fixture, graph){
 return replayPointedPair({weights:fixture.weights,...graph,collectOnly:true}).residuals;
}

function extendCoverTerms(source, target, certs, extraCount){
 if(source.genus===target.genus)return certs;
 const deltaA=target.weights.at(-1)-source.weights.at(-1);
 const deltaB=target.weights.at(-2)-source.weights.at(-2);
 if (source.weights.length!==target.weights.length||
     !source.weights.slice(0,-2).every((m,i)=>m===target.weights[i])||
     deltaA<0||deltaB<0||deltaA+deltaB!==target.genus-source.genus) {
  throw Error("invalid extra-row transport");
 }
 const mapping=rowTransport(source.genus,target.genus,deltaB);
 const to=[...rootedTriples(target.genus)].length;
 return certs.map(([mask,terms])=>[mask,terms.map(([i,p,q])=>{
   if(i<mapping.length)return [mapping[i],p,q];
   if(i>=mapping.length+extraCount)throw Error("unknown source extra row");
   return [to+i-mapping.length,p,q];
 })]);
}

function replayConeCover(fixture, source, read){
 const cover=source.caseCover;
 if(!cover?.positive||!cover.negatives?.length)throw Error("incomplete cone cover");
 const residuals=coverGraphData(fixture, cover.positive.graph);
 const oldResiduals=source.genus!==fixture.genus ? coverGraphData(source,cover.positive.graph) : null;
 const seen=new Set();
 const rows=[];
 for(const n of cover.negatives){
  if(seen.has(n.mask)||!residuals.has(n.mask))throw Error("invalid cover cut");
  seen.add(n.mask);
  const to=residuals.get(n.mask);
  if(oldResiduals){
   const f=oldResiduals.get(n.mask), sh=fixture.weights.at(-2)-source.weights.at(-2);
   const image=new Float64Array(to.length);
   for(let i=0;i<source.genus;i++)image[i]=f[i];
   for(let i=0;i<=source.genus;i++)image[fixture.genus+i+sh]=f[source.genus+i];
   if(to.some((x,i)=>x!==image[i]))throw Error("cone wall transport");
  }
  rows.push(to);
 }
 const solve=(item,extraRows)=>replayPointedPair({weights:fixture.weights,...item.graph,extraRows},
  extendCoverTerms(source,fixture,decode(read(item.name)),extraRows.length));
 const positive=solve(cover.positive,rows);
 const negatives=cover.negatives.map((n,i)=>solve(n,[rows[i].map(x=>-x)]));
 const certs=[positive,...negatives], proper=2**(fixture.weights.length-1)-1-fixture.weights.length;
 for(const [i,r] of certs.entries()){
  const want=i===0?cover.positive.terms:cover.negatives[i-1].terms;
  if(r.proper!==proper||r.singletons!==fixture.weights.length||r.terms!==want)throw Error("cone cover replay counts");
 }
 return {
  weights:fixture.weights,proper,singletons:fixture.weights.length,
  terms:certs.reduce((a,x)=>a+x.terms,0),
  coverCuts:certs.reduce((a,x)=>a+x.proper,0),
  coverSingletons:certs.reduce((a,x)=>a+x.singletons,0),
  walls:cover.negatives.map(x=>x.mask),
  positive,negatives
 };
}
const rows = [{"genus":28,"name":"g28-1","weights":[1,2,3,4,5,6,7,0,0],"scale":80640,"constraints":[],"terms":11903},
{"genus":29,"name":"g29-1","weights":[1,2,3,4,5,6,7,1,0],"scale":80640,"constraints":[],"terms":11969},
{"genus":29,"name":"g29-2","weights":[1,2,3,4,5,6,8,0,0],"scale":51840,"constraints":[21],"terms":12210},
{"genus":30,"name":"g30-1","weights":[1,2,3,4,5,6,7,2,0],"scale":80640,"constraints":[],"terms":12024},
{"genus":30,"name":"g30-2","weights":[1,2,3,4,5,6,7,1,1],"scale":80640,"constraints":[],"terms":12037},
{"genus":30,"name":"g30-3","weights":[1,2,3,4,5,6,8,1,0],"scale":51840,"constraints":[21],"terms":12214},
{"genus":30,"name":"g30-4","weights":[1,2,3,4,5,6,9,0,0],"scale":80640,"constraints":[],"terms":12697},
{"genus":30,"name":"g30-5","weights":[1,2,3,4,5,7,8,0,0],"scale":80640,"constraints":[],"terms":12801},
{"genus":31,"name":"g31-1","weights":[1,2,3,4,5,6,7,3,0],"scale":80640,"constraints":[],"terms":12119},
{"genus":31,"name":"g31-2","weights":[1,2,3,4,5,6,7,2,1],"scale":80640,"constraints":[],"terms":12010},
{"genus":31,"name":"g31-3","weights":[1,2,3,4,5,6,8,2,0],"scale":51840,"constraints":[21],"terms":12280},
{"genus":31,"name":"g31-4","weights":[1,2,3,4,5,6,8,1,1],"scale":51840,"constraints":[21],"terms":12288},
{"genus":31,"name":"g31-5","weights":[1,2,3,4,5,6,9,1,0],"scale":80640,"constraints":[],"terms":12803},
{"genus":31,"name":"g31-6","weights":[1,2,3,4,5,7,8,1,0],"scale":80640,"constraints":[],"terms":12911},
{"genus":31,"name":"g31-7","weights":[1,2,3,4,5,6,10,0,0],"scale":25344,"constraints":[63,87],"terms":13074},
{"genus":31,"name":"g31-8","weights":[1,2,3,4,5,7,9,0,0],"scale":80640,"constraints":[],"terms":13388},
{"genus":31,"name":"g31-9","weights":[1,2,3,4,6,7,8,0,0],"scale":51840,"constraints":[37],"terms":13083},
{"genus":32,"name":"g32-1","weights":[1,2,3,4,5,6,7,4,0],"scale":80640,"constraints":[],"terms":12263},
{"genus":32,"name":"g32-2","weights":[1,2,3,4,5,6,7,3,1],"scale":80640,"constraints":[],"terms":12229},
{"genus":32,"name":"g32-3","weights":[1,2,3,4,5,6,7,2,2],"scale":80640,"constraints":[],"terms":12135},
{"genus":32,"name":"g32-4","weights":[1,2,3,4,5,6,8,3,0],"scale":51840,"constraints":[21],"terms":12358},
{"genus":32,"name":"g32-5","weights":[1,2,3,4,5,6,8,2,1],"scale":51840,"constraints":[21],"terms":12408},
{"genus":32,"name":"g32-6","weights":[1,2,3,4,5,6,9,2,0],"scale":51840,"constraints":[7],"terms":12833},
{"genus":32,"name":"g32-7","weights":[1,2,3,4,5,6,9,1,1],"scale":80640,"constraints":[],"terms":12796},
{"genus":32,"name":"g32-8","weights":[1,2,3,4,5,7,8,2,0],"scale":51840,"constraints":[7],"terms":13016},
{"genus":32,"name":"g32-9","weights":[1,2,3,4,5,7,8,1,1],"scale":51840,"constraints":[7],"terms":12938},
{"genus":32,"name":"g32-10","weights":[1,2,3,4,5,6,10,1,0],"scale":25344,"constraints":[63,87],"terms":13125},
{"genus":32,"name":"g32-11","weights":[1,2,3,4,5,7,9,1,0],"scale":80640,"constraints":[],"terms":13494},
{"genus":32,"name":"g32-12","weights":[1,2,3,4,6,7,8,1,0],"scale":51840,"constraints":[37],"terms":13206},
{"genus":32,"name":"g32-13","weights":[1,2,3,4,5,6,11,0,0],"scale":51840,"constraints":[63],"terms":13764},
{"genus":32,"name":"g32-14","weights":[1,2,3,4,5,7,10,0,0],"scale":40320,"constraints":[61],"terms":13764},
{"genus":32,"name":"g32-15","weights":[1,2,3,4,5,8,9,0,0],"scale":80640,"constraints":[],"terms":13678},
{"genus":32,"name":"g32-16","weights":[1,2,3,4,6,7,9,0,0],"scale":80640,"constraints":[],"terms":13603},
{"genus":32,"name":"g32-17","weights":[1,2,3,5,6,7,8,0,0],"scale":80640,"constraints":[],"terms":13775},
{"genus":33,"name":"g33-1","weights":[1,2,3,4,5,6,7,5,0],"scale":80640,"constraints":[],"terms":12263},
{"genus":33,"name":"g33-2","weights":[1,2,3,4,5,6,7,4,1],"scale":80640,"constraints":[],"terms":12263},
{"genus":33,"name":"g33-3","weights":[1,2,3,4,5,6,7,3,2],"scale":80640,"constraints":[],"terms":12229},
{"genus":33,"name":"g33-4","weights":[1,2,3,4,5,6,8,4,0],"scale":51840,"constraints":[21],"terms":12358},
{"genus":33,"name":"g33-5","weights":[1,2,3,4,5,6,8,3,1],"scale":51840,"constraints":[21],"terms":12358},
{"genus":33,"name":"g33-6","weights":[1,2,3,4,5,6,8,2,2],"scale":51840,"constraints":[21],"terms":12408},
{"genus":33,"name":"g33-7","weights":[1,2,3,4,5,6,9,3,0],"scale":51840,"constraints":[7],"terms":12833},
{"genus":33,"name":"g33-8","weights":[1,2,3,4,5,6,9,2,1],"scale":51840,"constraints":[7],"terms":12833},
{"genus":33,"name":"g33-9","weights":[1,2,3,4,5,7,8,3,0],"scale":51840,"constraints":[7],"terms":13016},
{"genus":33,"name":"g33-10","weights":[1,2,3,4,5,7,8,2,1],"scale":51840,"constraints":[7],"terms":13016},
{"genus":33,"name":"g33-11","weights":[1,2,3,4,5,6,10,2,0],"scale":25344,"constraints":[63,87],"terms":13125},
{"genus":33,"name":"g33-12","weights":[1,2,3,4,5,6,10,1,1],"scale":25344,"constraints":[63,87],"terms":13125},
{"genus":33,"name":"g33-13","weights":[1,2,3,4,5,7,9,2,0],"scale":80640,"constraints":[],"terms":13494},
{"genus":33,"name":"g33-14","weights":[1,2,3,4,5,7,9,1,1],"scale":80640,"constraints":[],"terms":13494},
{"genus":33,"name":"g33-15","weights":[1,2,3,4,6,7,8,2,0],"scale":51840,"constraints":[37],"terms":13206},
{"genus":33,"name":"g33-16","weights":[1,2,3,4,6,7,8,1,1],"scale":51840,"constraints":[37],"terms":13206},
{"genus":33,"name":"g33-17","weights":[1,2,3,4,5,6,11,1,0],"scale":51840,"constraints":[63],"terms":13764},
{"genus":33,"name":"g33-18","weights":[1,2,3,4,5,7,10,1,0],"scale":40320,"constraints":[61],"terms":13764},
{"genus":33,"name":"g33-19","weights":[1,2,3,4,5,8,9,1,0],"scale":80640,"constraints":[],"terms":13678},
{"genus":33,"name":"g33-20","weights":[1,2,3,4,6,7,9,1,0],"scale":80640,"constraints":[],"terms":13603},
{"genus":33,"name":"g33-21","weights":[1,2,3,5,6,7,8,1,0],"scale":80640,"constraints":[],"terms":13775},
{"genus":33,"name":"g33-22","weights":[1,2,3,4,5,6,12,0,0],"scale":25344,"constraints":[63,87],"terms":13883},
{"genus":33,"name":"g33-23","weights":[1,2,3,4,5,7,11,0,0],"scale":80640,"constraints":[],"terms":14415},
{"genus":33,"name":"g33-24","weights":[1,2,3,4,5,8,10,0,0],"scale":31104,"constraints":[21,50],"terms":13965},
{"genus":33,"name":"g33-25","weights":[1,2,3,4,6,7,10,0,0],"scale":51840,"constraints":[63],"terms":14031},
{"genus":33,"name":"g33-26","weights":[1,2,3,4,6,8,9,0,0],"scale":25344,"constraints":[63,87],"terms":13853},
{"genus":33,"name":"g33-27","weights":[1,2,3,5,6,7,9,0,0],"scale":80640,"constraints":[],"terms":14190},
{"genus":33,"name":"g33-28","weights":[1,2,4,5,6,7,8,0,0],"scale":40320,"constraints":[43],"terms":14137},
{"genus":34,"name":"g34-1","weights":[1,2,3,4,5,6,7,6,0],"scale":80640,"constraints":[],"terms":11903,"source":"g28-1"},
{"genus":34,"name":"g34-2","weights":[1,2,3,4,5,6,7,5,1],"scale":80640,"constraints":[],"terms":11903,"source":"g28-1"},
{"genus":34,"name":"g34-3","weights":[1,2,3,4,5,6,7,4,2],"scale":80640,"constraints":[],"terms":11903,"source":"g28-1"},
{"genus":34,"name":"g34-4","weights":[1,2,3,4,5,6,7,3,3],"scale":80640,"constraints":[],"terms":11903,"source":"g28-1"},
{"genus":34,"name":"g34-5","weights":[1,2,3,4,5,6,8,5,0],"scale":51840,"constraints":[21],"terms":12210,"source":"g29-2"},
{"genus":34,"name":"g34-6","weights":[1,2,3,4,5,6,8,4,1],"scale":51840,"constraints":[21],"terms":12210,"source":"g29-2"},
{"genus":34,"name":"g34-7","weights":[1,2,3,4,5,6,8,3,2],"scale":51840,"constraints":[21],"terms":12210,"source":"g29-2"},
{"genus":34,"name":"g34-8","weights":[1,2,3,4,5,6,9,4,0],"scale":80640,"constraints":[],"terms":12697,"source":"g30-4"},
{"genus":34,"name":"g34-9","weights":[1,2,3,4,5,6,9,3,1],"scale":80640,"constraints":[],"terms":12697,"source":"g30-4"},
{"genus":34,"name":"g34-10","weights":[1,2,3,4,5,6,9,2,2],"scale":80640,"constraints":[],"terms":12697,"source":"g30-4"},
{"genus":34,"name":"g34-11","weights":[1,2,3,4,5,7,8,4,0],"scale":80640,"constraints":[],"terms":12801,"source":"g30-5"},
{"genus":34,"name":"g34-12","weights":[1,2,3,4,5,7,8,3,1],"scale":80640,"constraints":[],"terms":12801,"source":"g30-5"},
{"genus":34,"name":"g34-13","weights":[1,2,3,4,5,7,8,2,2],"scale":80640,"constraints":[],"terms":12801,"source":"g30-5"},
{"genus":34,"name":"g34-14","weights":[1,2,3,4,5,6,10,3,0],"scale":25344,"constraints":[63,87],"terms":13074,"source":"g31-7"},
{"genus":34,"name":"g34-15","weights":[1,2,3,4,5,6,10,2,1],"scale":25344,"constraints":[63,87],"terms":13074,"source":"g31-7"},
{"genus":34,"name":"g34-16","weights":[1,2,3,4,5,7,9,3,0],"scale":80640,"constraints":[],"terms":13388,"source":"g31-8"},
{"genus":34,"name":"g34-17","weights":[1,2,3,4,5,7,9,2,1],"scale":80640,"constraints":[],"terms":13388,"source":"g31-8"},
{"genus":34,"name":"g34-18","weights":[1,2,3,4,6,7,8,3,0],"scale":51840,"constraints":[37],"terms":13083,"source":"g31-9"},
{"genus":34,"name":"g34-19","weights":[1,2,3,4,6,7,8,2,1],"scale":51840,"constraints":[37],"terms":13083,"source":"g31-9"},
{"genus":34,"name":"g34-20","weights":[1,2,3,4,5,6,11,2,0],"scale":51840,"constraints":[63],"terms":13764,"source":"g32-13"},
{"genus":34,"name":"g34-21","weights":[1,2,3,4,5,6,11,1,1],"scale":51840,"constraints":[63],"terms":13764,"source":"g32-13"},
{"genus":34,"name":"g34-22","weights":[1,2,3,4,5,7,10,2,0],"scale":40320,"constraints":[61],"terms":13764,"source":"g32-14"},
{"genus":34,"name":"g34-23","weights":[1,2,3,4,5,7,10,1,1],"scale":40320,"constraints":[61],"terms":13764,"source":"g32-14"},
{"genus":34,"name":"g34-24","weights":[1,2,3,4,5,8,9,2,0],"scale":80640,"constraints":[],"terms":13678,"source":"g32-15"},
{"genus":34,"name":"g34-25","weights":[1,2,3,4,5,8,9,1,1],"scale":80640,"constraints":[],"terms":13678,"source":"g32-15"},
{"genus":34,"name":"g34-26","weights":[1,2,3,4,6,7,9,2,0],"scale":80640,"constraints":[],"terms":13603,"source":"g32-16"},
{"genus":34,"name":"g34-27","weights":[1,2,3,4,6,7,9,1,1],"scale":80640,"constraints":[],"terms":13603,"source":"g32-16"},
{"genus":34,"name":"g34-28","weights":[1,2,3,5,6,7,8,2,0],"scale":80640,"constraints":[],"terms":13775,"source":"g32-17"},
{"genus":34,"name":"g34-29","weights":[1,2,3,5,6,7,8,1,1],"scale":80640,"constraints":[],"terms":13775,"source":"g32-17"},
{"genus":34,"name":"g34-30","weights":[1,2,3,4,5,6,12,1,0],"scale":25344,"constraints":[63,87],"terms":13883,"source":"g33-22"},
{"genus":34,"name":"g34-31","weights":[1,2,3,4,5,7,11,1,0],"scale":80640,"constraints":[],"terms":14415,"source":"g33-23"},
{"genus":34,"name":"g34-32","weights":[1,2,3,4,5,8,10,1,0],"scale":31104,"constraints":[21,50],"terms":13965,"source":"g33-24"},
{"genus":34,"name":"g34-33","weights":[1,2,3,4,6,7,10,1,0],"scale":51840,"constraints":[63],"terms":14031,"source":"g33-25"},
{"genus":34,"name":"g34-34","weights":[1,2,3,4,6,8,9,1,0],"scale":25344,"constraints":[63,87],"terms":13853,"source":"g33-26"},
{"genus":34,"name":"g34-35","weights":[1,2,3,5,6,7,9,1,0],"scale":80640,"constraints":[],"terms":14190,"source":"g33-27"},
{"genus":34,"name":"g34-36","weights":[1,2,4,5,6,7,8,1,0],"scale":40320,"constraints":[43],"terms":14137,"source":"g33-28"},
{"genus":34,"name":"g34-37","weights":[1,2,3,4,5,6,13,0,0],"scale":51840,"constraints":[63],"terms":14743},
{"genus":34,"name":"g34-38","weights":[1,2,3,4,5,7,12,0,0],"scale":31104,"constraints":[15,63],"terms":14862},
{"genus":34,"name":"g34-39","weights":[1,2,3,4,5,8,11,0,0],"scale":51840,"constraints":[56],"terms":14920},
{"genus":34,"name":"g34-40","weights":[1,2,3,4,5,9,10,0,0],"scale":18048,"constraints":[30,71],"terms":14798},
{"genus":34,"name":"g34-41","weights":[1,2,3,4,6,7,11,0,0],"scale":40320,"constraints":[46],"terms":14789},
{"genus":34,"name":"g34-42","weights":[1,2,3,4,6,8,10,0,0],"caseCover":{"positive":{"name":"g34-42-positive","graph":{"scale":107280,"constraints":[],"mixture":[{"constraints":[135,248],"coefficient":1},{"constraints":[119,122,123,133,186],"coefficient":10}]},"terms":14450},"negatives":[{"mask":122,"name":"g34-42-negative-122","graph":{"scale":106656,"constraints":[],"mixture":[{"constraints":[119,122,123,126,133,186],"coefficient":13},{"constraints":[122,135],"coefficient":1}]},"terms":15334},{"mask":130,"name":"g34-42-negative-130","graph":{"scale":106656,"constraints":[],"mixture":[{"constraints":[119,122,123,126,133,186],"coefficient":13},{"constraints":[122,135],"coefficient":1}]},"terms":14888},{"mask":133,"name":"g34-42-negative-133","graph":{"scale":80640,"constraints":[],"mixture":[{"constraints":[122,123,133],"coefficient":2},{"constraints":[135,248],"coefficient":1}]},"terms":15232},{"mask":250,"name":"g34-42-negative-250","graph":{"scale":8064,"constraints":[7,95,122,135,248]},"terms":15241}]}},
{"genus":34,"name":"g34-43","weights":[1,2,3,4,7,8,9,0,0],"scale":40320,"constraints":[15],"terms":14931},
{"genus":34,"name":"g34-44","weights":[1,2,3,5,6,7,10,0,0],"scale":51840,"constraints":[42],"terms":14990},
{"genus":34,"name":"g34-45","weights":[1,2,3,5,6,8,9,0,0],"scale":51840,"constraints":[37],"terms":14692},
{"genus":34,"name":"g34-46","weights":[1,2,4,5,6,7,9,0,0],"scale":51840,"constraints":[37],"terms":14795},
{"genus":34,"name":"g34-47","weights":[1,3,4,5,6,7,8,0,0],"scale":51840,"constraints":[21],"terms":14532},
{"genus":35,"name":"g35-1","weights":[1,2,3,4,5,6,7,7,0],"scale":80640,"constraints":[],"terms":11903,"source":"g28-1"},
{"genus":35,"name":"g35-2","weights":[1,2,3,4,5,6,7,6,1],"scale":80640,"constraints":[],"terms":11903,"source":"g28-1"},
{"genus":35,"name":"g35-3","weights":[1,2,3,4,5,6,7,5,2],"scale":80640,"constraints":[],"terms":11903,"source":"g28-1"},
{"genus":35,"name":"g35-4","weights":[1,2,3,4,5,6,7,4,3],"scale":80640,"constraints":[],"terms":11903,"source":"g28-1"},
{"genus":35,"name":"g35-5","weights":[1,2,3,4,5,6,8,6,0],"scale":51840,"constraints":[21],"terms":12210,"source":"g29-2"},
{"genus":35,"name":"g35-6","weights":[1,2,3,4,5,6,8,5,1],"scale":51840,"constraints":[21],"terms":12210,"source":"g29-2"},
{"genus":35,"name":"g35-7","weights":[1,2,3,4,5,6,8,4,2],"scale":51840,"constraints":[21],"terms":12210,"source":"g29-2"},
{"genus":35,"name":"g35-8","weights":[1,2,3,4,5,6,8,3,3],"scale":51840,"constraints":[21],"terms":12210,"source":"g29-2"},
{"genus":35,"name":"g35-9","weights":[1,2,3,4,5,6,9,5,0],"scale":80640,"constraints":[],"terms":12697,"source":"g30-4"},
{"genus":35,"name":"g35-10","weights":[1,2,3,4,5,6,9,4,1],"scale":80640,"constraints":[],"terms":12697,"source":"g30-4"},
{"genus":35,"name":"g35-11","weights":[1,2,3,4,5,6,9,3,2],"scale":80640,"constraints":[],"terms":12697,"source":"g30-4"},
{"genus":35,"name":"g35-12","weights":[1,2,3,4,5,7,8,5,0],"scale":80640,"constraints":[],"terms":12801,"source":"g30-5"},
{"genus":35,"name":"g35-13","weights":[1,2,3,4,5,7,8,4,1],"scale":80640,"constraints":[],"terms":12801,"source":"g30-5"},
{"genus":35,"name":"g35-14","weights":[1,2,3,4,5,7,8,3,2],"scale":80640,"constraints":[],"terms":12801,"source":"g30-5"},
{"genus":35,"name":"g35-15","weights":[1,2,3,4,5,6,10,4,0],"scale":25344,"constraints":[63,87],"terms":13074,"source":"g31-7"},
{"genus":35,"name":"g35-16","weights":[1,2,3,4,5,6,10,3,1],"scale":25344,"constraints":[63,87],"terms":13074,"source":"g31-7"},
{"genus":35,"name":"g35-17","weights":[1,2,3,4,5,6,10,2,2],"scale":25344,"constraints":[63,87],"terms":13074,"source":"g31-7"},
{"genus":35,"name":"g35-18","weights":[1,2,3,4,5,7,9,4,0],"scale":80640,"constraints":[],"terms":13388,"source":"g31-8"},
{"genus":35,"name":"g35-19","weights":[1,2,3,4,5,7,9,3,1],"scale":80640,"constraints":[],"terms":13388,"source":"g31-8"},
{"genus":35,"name":"g35-20","weights":[1,2,3,4,5,7,9,2,2],"scale":80640,"constraints":[],"terms":13388,"source":"g31-8"},
{"genus":35,"name":"g35-21","weights":[1,2,3,4,6,7,8,4,0],"scale":51840,"constraints":[37],"terms":13083,"source":"g31-9"},
{"genus":35,"name":"g35-22","weights":[1,2,3,4,6,7,8,3,1],"scale":51840,"constraints":[37],"terms":13083,"source":"g31-9"},
{"genus":35,"name":"g35-23","weights":[1,2,3,4,6,7,8,2,2],"scale":51840,"constraints":[37],"terms":13083,"source":"g31-9"},
{"genus":35,"name":"g35-24","weights":[1,2,3,4,5,6,11,3,0],"scale":51840,"constraints":[63],"terms":13764,"source":"g32-13"},
{"genus":35,"name":"g35-25","weights":[1,2,3,4,5,6,11,2,1],"scale":51840,"constraints":[63],"terms":13764,"source":"g32-13"},
{"genus":35,"name":"g35-26","weights":[1,2,3,4,5,7,10,3,0],"scale":40320,"constraints":[61],"terms":13764,"source":"g32-14"},
{"genus":35,"name":"g35-27","weights":[1,2,3,4,5,7,10,2,1],"scale":40320,"constraints":[61],"terms":13764,"source":"g32-14"},
{"genus":35,"name":"g35-28","weights":[1,2,3,4,5,8,9,3,0],"scale":80640,"constraints":[],"terms":13678,"source":"g32-15"},
{"genus":35,"name":"g35-29","weights":[1,2,3,4,5,8,9,2,1],"scale":80640,"constraints":[],"terms":13678,"source":"g32-15"},
{"genus":35,"name":"g35-30","weights":[1,2,3,4,6,7,9,3,0],"scale":80640,"constraints":[],"terms":13603,"source":"g32-16"},
{"genus":35,"name":"g35-31","weights":[1,2,3,4,6,7,9,2,1],"scale":80640,"constraints":[],"terms":13603,"source":"g32-16"},
{"genus":35,"name":"g35-32","weights":[1,2,3,5,6,7,8,3,0],"scale":80640,"constraints":[],"terms":13775,"source":"g32-17"},
{"genus":35,"name":"g35-33","weights":[1,2,3,5,6,7,8,2,1],"scale":80640,"constraints":[],"terms":13775,"source":"g32-17"},
{"genus":35,"name":"g35-34","weights":[1,2,3,4,5,6,12,2,0],"scale":25344,"constraints":[63,87],"terms":13883,"source":"g33-22"},
{"genus":35,"name":"g35-35","weights":[1,2,3,4,5,6,12,1,1],"scale":25344,"constraints":[63,87],"terms":13883,"source":"g33-22"},
{"genus":35,"name":"g35-36","weights":[1,2,3,4,5,7,11,2,0],"scale":80640,"constraints":[],"terms":14415,"source":"g33-23"},
{"genus":35,"name":"g35-37","weights":[1,2,3,4,5,7,11,1,1],"scale":80640,"constraints":[],"terms":14415,"source":"g33-23"},
{"genus":35,"name":"g35-38","weights":[1,2,3,4,5,8,10,2,0],"scale":31104,"constraints":[21,50],"terms":13965,"source":"g33-24"},
{"genus":35,"name":"g35-39","weights":[1,2,3,4,5,8,10,1,1],"scale":31104,"constraints":[21,50],"terms":13965,"source":"g33-24"},
{"genus":35,"name":"g35-40","weights":[1,2,3,4,6,7,10,2,0],"scale":51840,"constraints":[63],"terms":14031,"source":"g33-25"},
{"genus":35,"name":"g35-41","weights":[1,2,3,4,6,7,10,1,1],"scale":51840,"constraints":[63],"terms":14031,"source":"g33-25"},
{"genus":35,"name":"g35-42","weights":[1,2,3,4,6,8,9,2,0],"scale":25344,"constraints":[63,87],"terms":13853,"source":"g33-26"},
{"genus":35,"name":"g35-43","weights":[1,2,3,4,6,8,9,1,1],"scale":25344,"constraints":[63,87],"terms":13853,"source":"g33-26"},
{"genus":35,"name":"g35-44","weights":[1,2,3,5,6,7,9,2,0],"scale":80640,"constraints":[],"terms":14190,"source":"g33-27"},
{"genus":35,"name":"g35-45","weights":[1,2,3,5,6,7,9,1,1],"scale":80640,"constraints":[],"terms":14190,"source":"g33-27"},
{"genus":35,"name":"g35-46","weights":[1,2,4,5,6,7,8,2,0],"scale":40320,"constraints":[43],"terms":14137,"source":"g33-28"},
{"genus":35,"name":"g35-47","weights":[1,2,4,5,6,7,8,1,1],"scale":40320,"constraints":[43],"terms":14137,"source":"g33-28"},
{"genus":35,"name":"g35-48","weights":[1,2,3,4,5,6,13,1,0],"scale":51840,"constraints":[63],"terms":14743,"source":"g34-37"},
{"genus":35,"name":"g35-49","weights":[1,2,3,4,5,7,12,1,0],"scale":31104,"constraints":[15,63],"terms":14862,"source":"g34-38"},
{"genus":35,"name":"g35-50","weights":[1,2,3,4,5,8,11,1,0],"scale":51840,"constraints":[56],"terms":14920,"source":"g34-39"},
{"genus":35,"name":"g35-51","weights":[1,2,3,4,5,9,10,1,0],"scale":18048,"constraints":[30,71],"terms":14798,"source":"g34-40"},
{"genus":35,"name":"g35-52","weights":[1,2,3,4,6,7,11,1,0],"scale":40320,"constraints":[46],"terms":14789,"source":"g34-41"},
{"genus":35,"name":"g35-53","weights":[1,2,3,4,6,8,10,1,0],"coverSource":"g34-42"},
{"genus":35,"name":"g35-54","weights":[1,2,3,4,7,8,9,1,0],"scale":40320,"constraints":[15],"terms":14931,"source":"g34-43"},
{"genus":35,"name":"g35-55","weights":[1,2,3,5,6,7,10,1,0],"scale":51840,"constraints":[42],"terms":14990,"source":"g34-44"},
{"genus":35,"name":"g35-56","weights":[1,2,3,5,6,8,9,1,0],"scale":51840,"constraints":[37],"terms":14692,"source":"g34-45"},
{"genus":35,"name":"g35-57","weights":[1,2,4,5,6,7,9,1,0],"scale":51840,"constraints":[37],"terms":14795,"source":"g34-46"},
{"genus":35,"name":"g35-58","weights":[1,3,4,5,6,7,8,1,0],"scale":51840,"constraints":[21],"terms":14532,"source":"g34-47"},
{"genus":35,"name":"g35-59","weights":[1,2,3,4,5,6,14,0,0],"scale":31104,"constraints":[23,63],"terms":15047},
{"genus":35,"name":"g35-60","weights":[1,2,3,4,5,7,13,0,0],"scale":25344,"constraints":[63,87],"terms":15333},
{"genus":35,"name":"g35-61","weights":[1,2,3,4,5,8,12,0,0],"scale":44640,"constraints":[],"terms":14955,"mixture":[{"constraints":[21,63,95],"coefficient":1},{"constraints":[31,59,95],"coefficient":1}]},
{"genus":35,"name":"g35-62","weights":[1,2,3,4,5,9,11,0,0],"scale":51840,"constraints":[28],"terms":15381},
{"genus":35,"name":"g35-63","weights":[1,2,3,4,6,7,12,0,0],"scale":31104,"constraints":[15,63],"terms":14867},
{"genus":35,"name":"g35-64","weights":[1,2,3,4,6,8,11,0,0],"scale":31104,"constraints":[41,69],"terms":15082},
{"genus":35,"name":"g35-65","weights":[1,2,3,4,6,9,10,0,0],"scale":24192,"constraints":[30,37],"terms":14981},
{"genus":35,"name":"g35-66","weights":[1,2,3,4,7,8,10,0,0],"scale":31104,"constraints":[21,56],"terms":15042},
{"genus":35,"name":"g35-67","weights":[1,2,3,5,6,7,11,0,0],"scale":25344,"constraints":[63,87],"terms":15340},
{"genus":35,"name":"g35-68","weights":[1,2,3,5,6,8,10,0,0],"scale":31104,"constraints":[13,38],"terms":14946},
{"genus":35,"name":"g35-69","weights":[1,2,3,5,7,8,9,0,0],"scale":51840,"constraints":[21],"terms":15357},
{"genus":35,"name":"g35-70","weights":[1,2,4,5,6,7,10,0,0],"scale":40320,"constraints":[43],"terms":14988},
{"genus":35,"name":"g35-71","weights":[1,2,4,5,6,8,9,0,0],"scale":40320,"constraints":[77],"terms":14978},
{"genus":35,"name":"g35-72","weights":[1,3,4,5,6,7,9,0,0],"scale":25344,"constraints":[63,87],"terms":15007},
{"genus":35,"name":"g35-73","weights":[2,3,4,5,6,7,8,0,0],"scale":51840,"constraints":[42],"terms":14369},
{"genus":36,"name":"g36-1","weights":[1,2,3,4,5,6,7,8,0],"source":"g28-1","scale":80640,"constraints":[],"terms":11903},
{"genus":36,"name":"g36-2","weights":[1,2,3,4,5,6,7,7,1],"source":"g28-1","scale":80640,"constraints":[],"terms":11903},
{"genus":36,"name":"g36-3","weights":[1,2,3,4,5,6,7,6,2],"source":"g28-1","scale":80640,"constraints":[],"terms":11903},
{"genus":36,"name":"g36-4","weights":[1,2,3,4,5,6,7,5,3],"source":"g28-1","scale":80640,"constraints":[],"terms":11903},
{"genus":36,"name":"g36-5","weights":[1,2,3,4,5,6,7,4,4],"source":"g28-1","scale":80640,"constraints":[],"terms":11903},
{"genus":36,"name":"g36-6","weights":[1,2,3,4,5,6,8,7,0],"source":"g29-2","scale":51840,"constraints":[21],"terms":12210},
{"genus":36,"name":"g36-7","weights":[1,2,3,4,5,6,8,6,1],"source":"g29-2","scale":51840,"constraints":[21],"terms":12210},
{"genus":36,"name":"g36-8","weights":[1,2,3,4,5,6,8,5,2],"source":"g29-2","scale":51840,"constraints":[21],"terms":12210},
{"genus":36,"name":"g36-9","weights":[1,2,3,4,5,6,8,4,3],"source":"g29-2","scale":51840,"constraints":[21],"terms":12210},
{"genus":36,"name":"g36-10","weights":[1,2,3,4,5,6,9,6,0],"source":"g30-4","scale":80640,"constraints":[],"terms":12697},
{"genus":36,"name":"g36-11","weights":[1,2,3,4,5,6,9,5,1],"source":"g30-4","scale":80640,"constraints":[],"terms":12697},
{"genus":36,"name":"g36-12","weights":[1,2,3,4,5,6,9,4,2],"source":"g30-4","scale":80640,"constraints":[],"terms":12697},
{"genus":36,"name":"g36-13","weights":[1,2,3,4,5,6,9,3,3],"source":"g30-4","scale":80640,"constraints":[],"terms":12697},
{"genus":36,"name":"g36-14","weights":[1,2,3,4,5,7,8,6,0],"source":"g30-5","scale":80640,"constraints":[],"terms":12801},
{"genus":36,"name":"g36-15","weights":[1,2,3,4,5,7,8,5,1],"source":"g30-5","scale":80640,"constraints":[],"terms":12801},
{"genus":36,"name":"g36-16","weights":[1,2,3,4,5,7,8,4,2],"source":"g30-5","scale":80640,"constraints":[],"terms":12801},
{"genus":36,"name":"g36-17","weights":[1,2,3,4,5,7,8,3,3],"source":"g30-5","scale":80640,"constraints":[],"terms":12801},
{"genus":36,"name":"g36-18","weights":[1,2,3,4,5,6,10,5,0],"source":"g31-7","scale":25344,"constraints":[63,87],"terms":13074},
{"genus":36,"name":"g36-19","weights":[1,2,3,4,5,6,10,4,1],"source":"g31-7","scale":25344,"constraints":[63,87],"terms":13074},
{"genus":36,"name":"g36-20","weights":[1,2,3,4,5,6,10,3,2],"source":"g31-7","scale":25344,"constraints":[63,87],"terms":13074},
{"genus":36,"name":"g36-21","weights":[1,2,3,4,5,7,9,5,0],"source":"g31-8","scale":80640,"constraints":[],"terms":13388},
{"genus":36,"name":"g36-22","weights":[1,2,3,4,5,7,9,4,1],"source":"g31-8","scale":80640,"constraints":[],"terms":13388},
{"genus":36,"name":"g36-23","weights":[1,2,3,4,5,7,9,3,2],"source":"g31-8","scale":80640,"constraints":[],"terms":13388},
{"genus":36,"name":"g36-24","weights":[1,2,3,4,6,7,8,5,0],"source":"g31-9","scale":51840,"constraints":[37],"terms":13083},
{"genus":36,"name":"g36-25","weights":[1,2,3,4,6,7,8,4,1],"source":"g31-9","scale":51840,"constraints":[37],"terms":13083},
{"genus":36,"name":"g36-26","weights":[1,2,3,4,6,7,8,3,2],"source":"g31-9","scale":51840,"constraints":[37],"terms":13083},
{"genus":36,"name":"g36-27","weights":[1,2,3,4,5,6,11,4,0],"source":"g32-13","scale":51840,"constraints":[63],"terms":13764},
{"genus":36,"name":"g36-28","weights":[1,2,3,4,5,6,11,3,1],"source":"g32-13","scale":51840,"constraints":[63],"terms":13764},
{"genus":36,"name":"g36-29","weights":[1,2,3,4,5,6,11,2,2],"source":"g32-13","scale":51840,"constraints":[63],"terms":13764},
{"genus":36,"name":"g36-30","weights":[1,2,3,4,5,7,10,4,0],"source":"g32-14","scale":40320,"constraints":[61],"terms":13764},
{"genus":36,"name":"g36-31","weights":[1,2,3,4,5,7,10,3,1],"source":"g32-14","scale":40320,"constraints":[61],"terms":13764},
{"genus":36,"name":"g36-32","weights":[1,2,3,4,5,7,10,2,2],"source":"g32-14","scale":40320,"constraints":[61],"terms":13764},
{"genus":36,"name":"g36-33","weights":[1,2,3,4,5,8,9,4,0],"source":"g32-15","scale":80640,"constraints":[],"terms":13678},
{"genus":36,"name":"g36-34","weights":[1,2,3,4,5,8,9,3,1],"source":"g32-15","scale":80640,"constraints":[],"terms":13678},
{"genus":36,"name":"g36-35","weights":[1,2,3,4,5,8,9,2,2],"source":"g32-15","scale":80640,"constraints":[],"terms":13678},
{"genus":36,"name":"g36-36","weights":[1,2,3,4,6,7,9,4,0],"source":"g32-16","scale":80640,"constraints":[],"terms":13603},
{"genus":36,"name":"g36-37","weights":[1,2,3,4,6,7,9,3,1],"source":"g32-16","scale":80640,"constraints":[],"terms":13603},
{"genus":36,"name":"g36-38","weights":[1,2,3,4,6,7,9,2,2],"source":"g32-16","scale":80640,"constraints":[],"terms":13603},
{"genus":36,"name":"g36-39","weights":[1,2,3,5,6,7,8,4,0],"source":"g32-17","scale":80640,"constraints":[],"terms":13775},
{"genus":36,"name":"g36-40","weights":[1,2,3,5,6,7,8,3,1],"source":"g32-17","scale":80640,"constraints":[],"terms":13775},
{"genus":36,"name":"g36-41","weights":[1,2,3,5,6,7,8,2,2],"source":"g32-17","scale":80640,"constraints":[],"terms":13775},
{"genus":36,"name":"g36-42","weights":[1,2,3,4,5,6,12,3,0],"source":"g33-22","scale":25344,"constraints":[63,87],"terms":13883},
{"genus":36,"name":"g36-43","weights":[1,2,3,4,5,6,12,2,1],"source":"g33-22","scale":25344,"constraints":[63,87],"terms":13883},
{"genus":36,"name":"g36-44","weights":[1,2,3,4,5,7,11,3,0],"source":"g33-23","scale":80640,"constraints":[],"terms":14415},
{"genus":36,"name":"g36-45","weights":[1,2,3,4,5,7,11,2,1],"source":"g33-23","scale":80640,"constraints":[],"terms":14415},
{"genus":36,"name":"g36-46","weights":[1,2,3,4,5,8,10,3,0],"source":"g33-24","scale":31104,"constraints":[21,50],"terms":13965},
{"genus":36,"name":"g36-47","weights":[1,2,3,4,5,8,10,2,1],"source":"g33-24","scale":31104,"constraints":[21,50],"terms":13965},
{"genus":36,"name":"g36-48","weights":[1,2,3,4,6,7,10,3,0],"source":"g33-25","scale":51840,"constraints":[63],"terms":14031},
{"genus":36,"name":"g36-49","weights":[1,2,3,4,6,7,10,2,1],"source":"g33-25","scale":51840,"constraints":[63],"terms":14031},
{"genus":36,"name":"g36-50","weights":[1,2,3,4,6,8,9,3,0],"source":"g33-26","scale":25344,"constraints":[63,87],"terms":13853},
{"genus":36,"name":"g36-51","weights":[1,2,3,4,6,8,9,2,1],"source":"g33-26","scale":25344,"constraints":[63,87],"terms":13853},
{"genus":36,"name":"g36-52","weights":[1,2,3,5,6,7,9,3,0],"source":"g33-27","scale":80640,"constraints":[],"terms":14190},
{"genus":36,"name":"g36-53","weights":[1,2,3,5,6,7,9,2,1],"source":"g33-27","scale":80640,"constraints":[],"terms":14190},
{"genus":36,"name":"g36-54","weights":[1,2,4,5,6,7,8,3,0],"source":"g33-28","scale":40320,"constraints":[43],"terms":14137},
{"genus":36,"name":"g36-55","weights":[1,2,4,5,6,7,8,2,1],"source":"g33-28","scale":40320,"constraints":[43],"terms":14137},
{"genus":36,"name":"g36-56","weights":[1,2,3,4,5,6,13,2,0],"source":"g34-37","scale":51840,"constraints":[63],"terms":14743},
{"genus":36,"name":"g36-57","weights":[1,2,3,4,5,6,13,1,1],"source":"g34-37","scale":51840,"constraints":[63],"terms":14743},
{"genus":36,"name":"g36-58","weights":[1,2,3,4,5,7,12,2,0],"source":"g34-38","scale":31104,"constraints":[15,63],"terms":14862},
{"genus":36,"name":"g36-59","weights":[1,2,3,4,5,7,12,1,1],"source":"g34-38","scale":31104,"constraints":[15,63],"terms":14862},
{"genus":36,"name":"g36-60","weights":[1,2,3,4,5,8,11,2,0],"source":"g34-39","scale":51840,"constraints":[56],"terms":14920},
{"genus":36,"name":"g36-61","weights":[1,2,3,4,5,8,11,1,1],"source":"g34-39","scale":51840,"constraints":[56],"terms":14920},
{"genus":36,"name":"g36-62","weights":[1,2,3,4,5,9,10,2,0],"source":"g34-40","scale":18048,"constraints":[30,71],"terms":14798},
{"genus":36,"name":"g36-63","weights":[1,2,3,4,5,9,10,1,1],"source":"g34-40","scale":18048,"constraints":[30,71],"terms":14798},
{"genus":36,"name":"g36-64","weights":[1,2,3,4,6,7,11,2,0],"source":"g34-41","scale":40320,"constraints":[46],"terms":14789},
{"genus":36,"name":"g36-65","weights":[1,2,3,4,6,7,11,1,1],"source":"g34-41","scale":40320,"constraints":[46],"terms":14789},
{"genus":36,"name":"g36-66","weights":[1,2,3,4,6,8,10,2,0],"coverSource":"g34-42"},
{"genus":36,"name":"g36-67","weights":[1,2,3,4,6,8,10,1,1],"coverSource":"g34-42"},
{"genus":36,"name":"g36-68","weights":[1,2,3,4,7,8,9,2,0],"source":"g34-43","scale":40320,"constraints":[15],"terms":14931},
{"genus":36,"name":"g36-69","weights":[1,2,3,4,7,8,9,1,1],"source":"g34-43","scale":40320,"constraints":[15],"terms":14931},
{"genus":36,"name":"g36-70","weights":[1,2,3,5,6,7,10,2,0],"source":"g34-44","scale":51840,"constraints":[42],"terms":14990},
{"genus":36,"name":"g36-71","weights":[1,2,3,5,6,7,10,1,1],"source":"g34-44","scale":51840,"constraints":[42],"terms":14990},
{"genus":36,"name":"g36-72","weights":[1,2,3,5,6,8,9,2,0],"source":"g34-45","scale":51840,"constraints":[37],"terms":14692},
{"genus":36,"name":"g36-73","weights":[1,2,3,5,6,8,9,1,1],"source":"g34-45","scale":51840,"constraints":[37],"terms":14692},
{"genus":36,"name":"g36-74","weights":[1,2,4,5,6,7,9,2,0],"source":"g34-46","scale":51840,"constraints":[37],"terms":14795},
{"genus":36,"name":"g36-75","weights":[1,2,4,5,6,7,9,1,1],"source":"g34-46","scale":51840,"constraints":[37],"terms":14795},
{"genus":36,"name":"g36-76","weights":[1,3,4,5,6,7,8,2,0],"source":"g34-47","scale":51840,"constraints":[21],"terms":14532},
{"genus":36,"name":"g36-77","weights":[1,3,4,5,6,7,8,1,1],"source":"g34-47","scale":51840,"constraints":[21],"terms":14532},
{"genus":36,"name":"g36-78","weights":[1,2,3,4,5,6,14,1,0],"source":"g35-59","scale":31104,"constraints":[23,63],"terms":15047},
{"genus":36,"name":"g36-79","weights":[1,2,3,4,5,7,13,1,0],"source":"g35-60","scale":25344,"constraints":[63,87],"terms":15333},
{"genus":36,"name":"g36-80","weights":[1,2,3,4,5,8,12,1,0],"source":"g35-61","scale":44640,"constraints":[],"terms":14955,"mixture":[{"constraints":[21,63,95],"coefficient":1},{"constraints":[31,59,95],"coefficient":1}]},
{"genus":36,"name":"g36-81","weights":[1,2,3,4,5,9,11,1,0],"source":"g35-62","scale":51840,"constraints":[28],"terms":15381},
{"genus":36,"name":"g36-82","weights":[1,2,3,4,6,7,12,1,0],"source":"g35-63","scale":31104,"constraints":[15,63],"terms":14867},
{"genus":36,"name":"g36-83","weights":[1,2,3,4,6,8,11,1,0],"source":"g35-64","scale":31104,"constraints":[41,69],"terms":15082},
{"genus":36,"name":"g36-84","weights":[1,2,3,4,6,9,10,1,0],"source":"g35-65","scale":24192,"constraints":[30,37],"terms":14981},
{"genus":36,"name":"g36-85","weights":[1,2,3,4,7,8,10,1,0],"source":"g35-66","scale":31104,"constraints":[21,56],"terms":15042},
{"genus":36,"name":"g36-86","weights":[1,2,3,5,6,7,11,1,0],"source":"g35-67","scale":25344,"constraints":[63,87],"terms":15340},
{"genus":36,"name":"g36-87","weights":[1,2,3,5,6,8,10,1,0],"source":"g35-68","scale":31104,"constraints":[13,38],"terms":14946},
{"genus":36,"name":"g36-88","weights":[1,2,3,5,7,8,9,1,0],"source":"g35-69","scale":51840,"constraints":[21],"terms":15357},
{"genus":36,"name":"g36-89","weights":[1,2,4,5,6,7,10,1,0],"source":"g35-70","scale":40320,"constraints":[43],"terms":14988},
{"genus":36,"name":"g36-90","weights":[1,2,4,5,6,8,9,1,0],"source":"g35-71","scale":40320,"constraints":[77],"terms":14978},
{"genus":36,"name":"g36-91","weights":[1,3,4,5,6,7,9,1,0],"source":"g35-72","scale":25344,"constraints":[63,87],"terms":15007},
{"genus":36,"name":"g36-92","weights":[2,3,4,5,6,7,8,1,0],"source":"g35-73","scale":51840,"constraints":[42],"terms":14369},
{"genus":36,"name":"g36-93","weights":[1,2,3,4,5,6,15,0,0],"scale":25344,"constraints":[63,87],"terms":15507},
{"genus":36,"name":"g36-94","weights":[1,2,3,4,5,7,14,0,0],"scale":36288,"constraints":[26,63],"terms":15606},
{"genus":36,"name":"g36-95","weights":[1,2,3,4,5,8,13,0,0],"scale":36288,"constraints":[26,63],"terms":15583},
{"genus":36,"name":"g36-96","weights":[1,2,3,4,5,9,12,0,0],"scale":40320,"constraints":[90],"terms":15497},
{"genus":36,"name":"g36-97","weights":[1,2,3,4,5,10,11,0,0],"scale":29856,"constraints":[],"terms":15301,"mixture":[{"constraints":[30,35,159,224],"coefficient":1},{"constraints":[63,95,159,224],"coefficient":1}]},
{"genus":36,"name":"g36-98","weights":[1,2,3,4,6,7,13,0,0],"scale":36288,"constraints":[11,63],"terms":15853},
{"genus":36,"name":"g36-99","weights":[1,2,3,4,6,8,12,0,0],"caseCover":{"positive":{"name":"g36-99-positive","graph":{"scale":31152,"constraints":[],"mixture":[{"constraints":[58,120,123],"coefficient":1},{"constraints":[19,58,120,122,123],"coefficient":1}]},"terms":14100},"negatives":[{"name":"g36-99-negative-122","mask":122,"graph":{"scale":18720,"constraints":[58,120,122,123]},"terms":15336},{"name":"g36-99-negative-133","mask":133,"graph":{"scale":13536,"constraints":[58,120,122,123,133,250]},"terms":15278},{"name":"g36-99-negative-135","mask":135,"graph":{"scale":8160,"constraints":[58,120,122,123,135,248]},"terms":15323},{"name":"g36-99-negative-141","mask":141,"graph":{"scale":4608,"constraints":[58,120,122,123,126,141,242]},"terms":15213},{"name":"g36-99-negative-151","mask":151,"graph":{"scale":5584,"constraints":[58,120,123,151,232]},"terms":15250},{"name":"g36-99-negative-165","mask":165,"graph":{"scale":5600,"constraints":[58,120,122,123,165,218]},"terms":15425},{"name":"g36-99-negative-218","mask":218,"graph":{"scale":5600,"constraints":[58,120,122,123,165,218]},"terms":15425},{"name":"g36-99-negative-232","mask":232,"graph":{"scale":5584,"constraints":[58,120,123,151,232]},"terms":15250},{"name":"g36-99-negative-242","mask":242,"graph":{"scale":4608,"constraints":[58,120,122,123,126,141,242]},"terms":15213},{"name":"g36-99-negative-248","mask":248,"graph":{"scale":8160,"constraints":[58,120,122,123,135,248]},"terms":15323},{"name":"g36-99-negative-250","mask":250,"graph":{"scale":13536,"constraints":[58,120,122,123,133,250]},"terms":15278}]}},
{"genus":36,"name":"g36-100","weights":[1,2,3,4,6,9,11,0,0],"scale":80640,"constraints":[],"terms":15704},
{"genus":36,"name":"g36-101","weights":[1,2,3,4,7,8,11,0,0],"scale":51840,"constraints":[56],"terms":16064},
{"genus":36,"name":"g36-102","weights":[1,2,3,4,7,9,10,0,0],"scale":31104,"constraints":[23,63],"terms":15877},
{"genus":36,"name":"g36-103","weights":[1,2,3,5,6,7,12,0,0],"scale":24192,"constraints":[50,135],"terms":15500},
{"genus":36,"name":"g36-104","weights":[1,2,3,5,6,8,11,0,0],"scale":51840,"constraints":[56],"terms":15657},
{"genus":36,"name":"g36-105","weights":[1,2,3,5,6,9,10,0,0],"scale":51840,"constraints":[42],"terms":15725},
{"genus":36,"name":"g36-106","weights":[1,2,3,5,7,8,10,0,0],"scale":11056,"constraints":[21,42,56,119,126],"terms":15313},
{"genus":36,"name":"g36-107","weights":[1,2,3,6,7,8,9,0,0],"scale":25344,"constraints":[63,87],"terms":15463},
{"genus":36,"name":"g36-108","weights":[1,2,4,5,6,7,11,0,0],"scale":36288,"constraints":[25,63],"terms":15660},
{"genus":36,"name":"g36-109","weights":[1,2,4,5,6,8,10,0,0],"scale":17280,"constraints":[119,126,137,246],"terms":14577},
{"genus":36,"name":"g36-110","weights":[1,2,4,5,7,8,9,0,0],"scale":31104,"constraints":[41,69],"terms":16096},
{"genus":36,"name":"g36-111","weights":[1,3,4,5,6,7,10,0,0],"scale":51840,"constraints":[63],"terms":15699},
{"genus":36,"name":"g36-112","weights":[1,3,4,5,6,8,9,0,0],"scale":51840,"constraints":[42],"terms":15647},
{"genus":36,"name":"g36-113","weights":[2,3,4,5,6,7,9,0,0],"scale":31104,"constraints":[15,63],"terms":15152},
{"genus":36,"name":"g36-114","weights":[1,2,3,4,5,6,7,8,0,0],"scale":725760,"constraints":[],"terms":33300}];

const byName = new Map(rows.map(row => [row.name,row]));
if(byName.size!==rows.length)throw Error("duplicate fixture name");
function readWitness(row) {
 const dir = row.genus <= 33 ? "../two-pointed-through-33/certificates/" : row.genus<=35 ? "../two-pointed-through-35/certificates/" : "certificates/";
 return decode(readFileSync(new URL(dir+row.name+".txt",import.meta.url),"utf8").trim());
}
function readCover(name,genus) {
 const dir=genus<=35?"../two-pointed-through-35/certificates/":"certificates/";
 return readFileSync(new URL(dir+name+".txt",import.meta.url),"utf8").trim();
}
for(let genus=28;genus<=36;genus++){
 const pending=new Set(census(genus).map(weights=>weights.join()));
 for(const row of rows.filter(x=>x.genus===genus)){
  if(!pending.delete(row.weights.join()))throw Error("unexpected census entry");
  if(row.caseCover||row.coverSource){
   const source=row.caseCover?row:byName.get(row.coverSource);
   if(!source?.caseCover)throw Error("missing source cone cover");
   const r=replayConeCover(row,source,name=>readCover(name,source.genus));
   console.log(JSON.stringify({genus,name:row.name,...r}));
   continue;
  }
  const source=row.source?byName.get(row.source):null;
  if(row.source&&(!source||source.source||source.caseCover||source.genus>=row.genus))throw Error("invalid source witness");
  const cert=source?transportCertificate(source,row,readWitness(source)):readWitness(row);
  const r=replayPointedPair(row,cert);
  if(r.terms!==row.terms||r.proper!==2**(row.weights.length-1)-1-row.weights.length||r.singletons!==row.weights.length)throw Error("unexpected verification counts");
  console.log(JSON.stringify({genus,name:row.name,...r}));
 }
 if(pending.size)throw Error("missing census entry");
}
