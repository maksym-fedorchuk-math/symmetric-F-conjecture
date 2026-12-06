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

function replay({weights,scale,certs,constraints=[],diagnostic=null,fullCyclic=false}) {
 const n=weights.reduce((s,a)=>s+a,0), g=n/2, k=weights.length, limit=2**(k-1);
 if(!Number.isInteger(g)||weights.at(-1)<g)throw Error("unexpected distinguished mass");
 const v=()=>Array(g).fill(0n);
 function add(row,s,value) {
  const j=Math.min(s,n-s);
  if(j>0) row[j-1]+=value;
 }
 const facts=[1n];
 for(let i=1;i<k;i++)facts.push(facts[i-1]*BigInt(i));
 const masks=Array.from({length:2**k},(_,S)=>weights.reduce((z,a,i)=>z+((S>>i)&1)*a,0));
 const rows=[];
 for(let a=1;3*a<=g;a++)for(let b=a;a+2*b<=g;b++)for(let c=b;a+b+c<=g;c++){
  const r=v();
  for(const s of [a,b,c,a+b+c]) add(r,s,1n);
  for(const s of [a+b,a+c,b+c]) add(r,s,-1n);
  rows.push(r);
 }
 if(rows.length===0) throw Error("missing F rows");
 let orderCount=0n;
 const edges=[];
 const index=Array.from({length:k},()=>[]);
 for(let i=0;i<k;i++)for(let j=i+1;j<k;j++) {
  const edge=v(); index[i][j]=edge; edges.push({i,j,edge});
 }
 function accumulate(order, remaining) {
  if(remaining.length) {
   for(const a of remaining) accumulate([...order,a],remaining.filter(b=>b!==a));
   return;
  }
  for(const S of constraints) {
   let transitions=0;
   for(let p=0;p<k;p++) if(((S>>order[p])^(S>>order[(p+1)%k]))&1) transitions++;
   if(transitions>4)return;
  }
  orderCount++;
  for(let a=0;a<k;a++){
   const i=order[a]; let s=0;
   for(let b=a+1;b<k;b++){
    const j=order[b],x=weights[i],y=weights[j],edge=index[Math.min(i,j)][Math.max(i,j)];
    for(const t of [s+x,s+y])add(edge,t,1n);
    for(const t of [s,s+x+y])add(edge,t,-1n);
    s+=y;
   }
  }
 }

 if (constraints.length || fullCyclic) accumulate([k-1],Array.from({length:k-1},(_,i)=>i));
 else {
  orderCount=facts[k-1];
  for(const {i,j,edge} of edges) {
   const avail=Array.from({length:k},(_,a)=>a).filter(a=>a!==i&&a!==j);
   for(let S=0;S<2**avail.length;S++){
    let s=0,t=0;
    for(let h=0;h<avail.length;h++)if((S>>h)&1){s+=weights[avail[h]];t++}
    const v=facts[t]*facts[avail.length-t],x=weights[i],y=weights[j];
    add(edge,s+x,v);add(edge,s+y,v);add(edge,s,-v);add(edge,s+x+y,-v);
   }
  }
 }

 if(orderCount<=0n) throw Error("cyclic order set is empty");
 const multiplier=2n*orderCount;
 if(constraints.length && multiplier!==BigInt(scale))throw Error("cyclic order count or scale mismatch");
 if(diagnostic) {
  const f=diagnostic.values.map(BigInt);
  const dot=(row)=>row.reduce((a,x,i)=>a+x*f[i],0n);
  if(f.length!==g || rows.some(row=>dot(row)<0n)) throw Error("diagnostic is not rooted F-nef");
  const S=diagnostic.cut, cut=v();
  for(const {i,j,edge} of edges)if(((S>>i)^(S>>j))&1)
   for(let j=0;j<g;j++)cut[j]+=edge[j];
  add(cut,masks[S],-multiplier);
  const value=dot(cut);
  if(value*BigInt(diagnostic.den)!==multiplier*BigInt(diagnostic.num)) throw Error("wrong diagnostic slack");
  if(!certs) return {orderCount:String(orderCount),slack:diagnostic.num+"/"+diagnostic.den};
 }
 const certificates=new Map(certs);
 if(certificates.size!==certs.length)throw Error("duplicate cut");
 let proper=0,singletons=0,terms=0;
 for(let S=1;S<limit;S++){
  const cut=v();
  for(const {i,j,edge} of edges)if(((S>>i)^(S>>j))&1)
   for(let j=0;j<g;j++)cut[j]+=edge[j];
  add(cut,masks[S],-multiplier);
  if((S&(S-1))===0||S===limit-1){
   if(cut.some(Boolean)||certificates.has(S))throw Error("singleton equality");
   singletons++;
   continue;
  }
  const items=certificates.get(S);
  if(!items)throw Error("missing cut");
  const expected=v();
  const fractions=items.map(([i,p,q])=>[i,BigInt(p),BigInt(q)]);
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  let common=1n;
  for(const [i,p,q] of fractions){
   if(!rows[i]||p<0n||q<1n)throw Error("invalid source term");
   common=common/gcd(common,q)*q;
  }
  for(const [i,p,q] of fractions)for(let j=0;j<g;j++)expected[j]+=rows[i][j]*p*(common/q);
  if(cut.some((x,j)=>x*common*BigInt(scale)!==expected[j]*multiplier)) throw Error("full-coordinate mismatch for "+S);
  proper++;
  terms+=items.length;
 }
 if(proper!==certificates.size)throw Error("extraneous cut");
 return {weights,rows:rows.length,proper,singletons,terms,orderCount:String(orderCount)};
}




const cases = [
{"name":"g53-pattern-1","g":53,"weights":[1,2,3,4,6,7,8,22,53],"terms":11797,"scale":51840,"constraints":[37]},
{"name":"g53-pattern-2","g":53,"weights":[1,2,3,4,6,7,9,21,53],"terms":11817,"scale":80640,"constraints":[]},
{"name":"g53-pattern-3","g":53,"weights":[1,2,3,4,6,7,10,20,53],"terms":11730,"scale":51840,"constraints":[37]},
{"name":"g53-pattern-4","g":53,"weights":[1,2,3,4,6,7,11,19,53],"terms":12027,"scale":80640,"constraints":[]},
{"name":"g53-pattern-5","g":53,"weights":[1,2,3,4,6,7,12,18,53],"terms":11625,"scale":40320,"constraints":[47]},
{"name":"g53-pattern-6","g":53,"weights":[1,2,3,4,6,7,13,17,53],"terms":12038,"scale":80640,"constraints":[]},
{"name":"g53-pattern-7","g":53,"weights":[1,2,3,4,6,7,14,16,53],"terms":11785,"scale":40320,"constraints":[61]},
{"name":"g53-pattern-8","g":53,"weights":[1,2,3,4,6,8,9,20,53],"terms":11758,"scale":51840,"constraints":[69]},
{"name":"g53-pattern-9","g":53,"weights":[1,2,3,4,6,8,11,18,53],"terms":11810,"scale":51840,"constraints":[69]},
{"name":"g53-pattern-10","g":53,"weights":[1,2,3,4,6,8,12,17,53],"terms":11805,"scale":51840,"constraints":[133]},
{"name":"g53-pattern-11","g":53,"weights":[1,2,3,4,6,8,13,16,53],"terms":11818,"scale":51840,"constraints":[69]},
{"name":"g53-pattern-12","g":53,"weights":[1,2,3,4,6,8,14,15,53],"terms":11723,"scale":20160,"constraints":[62,199]},
{"name":"g53-pattern-13","g":53,"weights":[1,2,3,4,6,9,10,18,53],"terms":11673,"scale":20160,"constraints":[30,55]},
{"name":"g53-pattern-14","g":53,"weights":[1,2,3,4,6,9,11,17,53],"terms":11966,"scale":80640,"constraints":[]},
{"name":"g53-pattern-15","g":53,"weights":[1,2,3,4,6,9,12,16,53],"terms":11618,"scale":24192,"constraints":[11,55]},
{"name":"g53-pattern-16","g":53,"weights":[1,2,3,4,6,9,13,15,53],"terms":11875,"scale":80640,"constraints":[]},
{"name":"g53-pattern-17","g":53,"weights":[1,2,3,4,6,10,11,16,53],"terms":11846,"scale":51840,"constraints":[69]},
{"name":"g53-pattern-18","g":53,"weights":[1,2,3,4,6,10,12,15,53],"terms":11677,"scale":51840,"constraints":[133]},
{"name":"g53-pattern-19","g":53,"weights":[1,2,3,4,6,10,13,14,53],"terms":11838,"scale":51840,"constraints":[69]},
{"name":"g53-pattern-20","g":53,"weights":[1,2,3,4,6,11,12,14,53],"terms":11737,"scale":51840,"constraints":[37]},
{"name":"g53-pattern-21","g":53,"weights":[1,2,3,4,7,8,9,19,53],"terms":12029,"scale":80640,"constraints":[]},
{"name":"g53-pattern-22","g":53,"weights":[1,2,3,4,7,8,10,18,53],"terms":11796,"scale":51840,"constraints":[21]},
{"name":"g53-pattern-23","g":53,"weights":[1,2,3,4,7,8,11,17,53],"terms":11992,"scale":80640,"constraints":[]},
{"name":"g53-pattern-24","g":53,"weights":[1,2,3,4,7,8,12,16,53],"terms":11667,"scale":23040,"constraints":[15,23]},
{"name":"g53-pattern-25","g":53,"weights":[1,2,3,4,7,8,13,15,53],"terms":12006,"scale":40320,"constraints":[142]},
{"name":"g53-pattern-26","g":53,"weights":[1,2,3,4,7,9,10,17,53],"terms":11939,"scale":80640,"constraints":[]},
{"name":"g53-pattern-27","g":53,"weights":[1,2,3,4,7,9,11,16,53],"terms":12047,"scale":80640,"constraints":[]},
{"name":"g53-pattern-28","g":53,"weights":[1,2,3,4,7,9,12,15,53],"terms":11865,"scale":51840,"constraints":[26]},
{"name":"g53-pattern-29","g":53,"weights":[1,2,3,4,7,9,13,14,53],"terms":11993,"scale":80640,"constraints":[]},
{"name":"g53-pattern-30","g":53,"weights":[1,2,3,4,7,10,11,15,53],"terms":11967,"scale":80640,"constraints":[]},
{"name":"g53-pattern-31","g":53,"weights":[1,2,3,4,7,10,12,14,53],"terms":11778,"scale":51840,"constraints":[21]},
{"name":"g53-pattern-32","g":53,"weights":[1,2,3,4,7,11,12,13,53],"terms":12013,"scale":51840,"constraints":[159]},
{"name":"g53-pattern-33","g":53,"weights":[1,2,3,4,8,9,10,16,53],"terms":11733,"scale":51840,"constraints":[37]},
{"name":"g53-pattern-34","g":53,"weights":[1,2,3,4,8,9,11,15,53],"terms":11974,"scale":80640,"constraints":[]},
{"name":"g53-pattern-35","g":53,"weights":[1,2,3,4,8,9,12,14,53],"terms":11728,"scale":51840,"constraints":[37]},
{"name":"g53-pattern-36","g":53,"weights":[1,2,3,4,8,10,11,14,53],"terms":11805,"scale":51840,"constraints":[69]},
{"name":"g53-pattern-37","g":53,"weights":[1,2,3,4,8,10,12,13,53],"terms":11769,"scale":51840,"constraints":[133]},
{"name":"g53-pattern-38","g":53,"weights":[1,2,3,4,9,10,11,13,53],"terms":12012,"scale":80640,"constraints":[]},
{"name":"g53-pattern-39","g":53,"weights":[1,2,3,5,6,7,8,21,53],"terms":11983,"scale":80640,"constraints":[]},
{"name":"g53-pattern-40","g":53,"weights":[1,2,3,5,6,7,9,20,53],"terms":11940,"scale":80640,"constraints":[]},
{"name":"g53-pattern-41","g":53,"weights":[1,2,3,5,6,7,10,19,53],"terms":11987,"scale":80640,"constraints":[]},
{"name":"g53-pattern-42","g":53,"weights":[1,2,3,5,6,7,11,18,53],"terms":11907,"scale":80640,"constraints":[]},
{"name":"g53-pattern-43","g":53,"weights":[1,2,3,5,6,7,12,17,53],"terms":11949,"scale":80640,"constraints":[]},
{"name":"g53-pattern-44","g":53,"weights":[1,2,3,5,6,7,13,16,53],"terms":11973,"scale":80640,"constraints":[]},
{"name":"g53-pattern-45","g":53,"weights":[1,2,3,5,6,7,14,15,53],"terms":11891,"scale":40320,"constraints":[62]},
{"name":"g53-pattern-46","g":53,"weights":[1,2,3,5,6,8,9,19,53],"terms":11929,"scale":80640,"constraints":[]},
{"name":"g53-pattern-47","g":53,"weights":[1,2,3,5,6,8,10,18,53],"terms":11727,"scale":51840,"constraints":[13]},
{"name":"g53-pattern-48","g":53,"weights":[1,2,3,5,6,8,11,17,53],"terms":11965,"scale":80640,"constraints":[]},
{"name":"g53-pattern-49","g":53,"weights":[1,2,3,5,6,8,12,16,53],"terms":11704,"scale":51840,"constraints":[13]},
{"name":"g53-pattern-50","g":53,"weights":[1,2,3,5,6,8,13,15,53],"terms":11950,"scale":80640,"constraints":[]},
{"name":"g53-pattern-51","g":53,"weights":[1,2,3,5,6,9,10,17,53],"terms":12006,"scale":80640,"constraints":[]},
{"name":"g53-pattern-52","g":53,"weights":[1,2,3,5,6,9,11,16,53],"terms":11987,"scale":80640,"constraints":[]},
{"name":"g53-pattern-53","g":53,"weights":[1,2,3,5,6,9,13,14,53],"terms":11944,"scale":80640,"constraints":[]},
{"name":"g53-pattern-54","g":53,"weights":[1,2,3,5,6,10,11,15,53],"terms":11874,"scale":80640,"constraints":[]},
{"name":"g53-pattern-55","g":53,"weights":[1,2,3,5,6,10,12,14,53],"terms":11785,"scale":51840,"constraints":[13]},
{"name":"g53-pattern-56","g":53,"weights":[1,2,3,5,6,11,12,13,53],"terms":11961,"scale":51840,"constraints":[159]},
{"name":"g53-pattern-57","g":53,"weights":[1,2,3,5,7,8,9,18,53],"terms":11922,"scale":80640,"constraints":[]},
{"name":"g53-pattern-58","g":53,"weights":[1,2,3,5,7,8,10,17,53],"terms":12019,"scale":80640,"constraints":[]},
{"name":"g53-pattern-59","g":53,"weights":[1,2,3,5,7,8,11,16,53],"terms":11939,"scale":80640,"constraints":[]},
{"name":"g53-pattern-60","g":53,"weights":[1,2,3,5,7,8,12,15,53],"terms":11874,"scale":80640,"constraints":[]},
{"name":"g53-pattern-61","g":53,"weights":[1,2,3,5,7,8,13,14,53],"terms":11957,"scale":80640,"constraints":[]},
{"name":"g53-pattern-62","g":53,"weights":[1,2,3,5,7,9,10,16,53],"terms":11969,"scale":80640,"constraints":[]},
{"name":"g53-pattern-63","g":53,"weights":[1,2,3,5,7,9,11,15,53],"terms":11945,"scale":80640,"constraints":[]},
{"name":"g53-pattern-64","g":53,"weights":[1,2,3,5,7,9,12,14,53],"terms":11864,"scale":80640,"constraints":[]},
{"name":"g53-pattern-65","g":53,"weights":[1,2,3,5,7,10,11,14,53],"terms":11944,"scale":80640,"constraints":[]},
{"name":"g53-pattern-66","g":53,"weights":[1,2,3,5,7,10,12,13,53],"terms":11960,"scale":80640,"constraints":[]},
{"name":"g53-pattern-67","g":53,"weights":[1,2,3,5,8,9,10,15,53],"terms":11830,"scale":80640,"constraints":[]},
{"name":"g53-pattern-68","g":53,"weights":[1,2,3,5,8,9,11,14,53],"terms":12022,"scale":80640,"constraints":[]},
{"name":"g53-pattern-69","g":53,"weights":[1,2,3,5,8,9,12,13,53],"terms":11958,"scale":80640,"constraints":[]},
{"name":"g53-pattern-70","g":53,"weights":[1,2,3,5,8,10,11,13,53],"terms":11954,"scale":80640,"constraints":[]},
{"name":"g53-pattern-71","g":53,"weights":[1,2,3,5,9,10,11,12,53],"terms":11876,"scale":80640,"constraints":[]},
{"name":"g53-pattern-72","g":53,"weights":[1,2,3,6,7,8,9,17,53],"terms":11917,"scale":80640,"constraints":[]},
{"name":"g53-pattern-73","g":53,"weights":[1,2,3,6,7,8,10,16,53],"terms":11755,"scale":51840,"constraints":[21]},
{"name":"g53-pattern-74","g":53,"weights":[1,2,3,6,7,8,11,15,53],"terms":11951,"scale":80640,"constraints":[]},
{"name":"g53-pattern-75","g":53,"weights":[1,2,3,6,7,8,12,14,53],"terms":11710,"scale":51840,"constraints":[21]},
{"name":"g53-pattern-76","g":53,"weights":[1,2,3,6,7,9,10,15,53],"terms":11821,"scale":80640,"constraints":[]},
{"name":"g53-pattern-77","g":53,"weights":[1,2,3,6,7,9,11,14,53],"terms":11905,"scale":80640,"constraints":[]},
{"name":"g53-pattern-78","g":53,"weights":[1,2,3,6,7,9,12,13,53],"terms":11844,"scale":40320,"constraints":[147]},
{"name":"g53-pattern-79","g":53,"weights":[1,2,3,6,7,10,11,13,53],"terms":11969,"scale":80640,"constraints":[]},
{"name":"g53-pattern-80","g":53,"weights":[1,2,3,6,8,9,10,14,53],"terms":11774,"scale":25344,"constraints":[11,39]},
{"name":"g53-pattern-81","g":53,"weights":[1,2,3,6,8,9,11,13,53],"terms":11912,"scale":80640,"constraints":[]},
{"name":"g53-pattern-82","g":53,"weights":[1,2,3,6,8,10,11,12,53],"terms":11739,"scale":51840,"constraints":[69]},
{"name":"g53-pattern-83","g":53,"weights":[1,2,3,7,8,9,10,13,53],"terms":11979,"scale":80640,"constraints":[]},
{"name":"g53-pattern-84","g":53,"weights":[1,2,3,7,8,9,11,12,53],"terms":11917,"scale":80640,"constraints":[]},
{"name":"g53-pattern-85","g":53,"weights":[1,2,4,5,6,7,8,20,53],"terms":11749,"scale":40320,"constraints":[43]},
{"name":"g53-pattern-86","g":53,"weights":[1,2,4,5,6,7,9,19,53],"terms":11986,"scale":80640,"constraints":[]},
{"name":"g53-pattern-87","g":53,"weights":[1,2,4,5,6,7,10,18,53],"terms":11855,"scale":40320,"constraints":[43]},
{"name":"g53-pattern-88","g":53,"weights":[1,2,4,5,6,7,11,17,53],"terms":11989,"scale":80640,"constraints":[]},
{"name":"g53-pattern-89","g":53,"weights":[1,2,4,5,6,7,12,16,53],"terms":11778,"scale":40320,"constraints":[43]},
{"name":"g53-pattern-90","g":53,"weights":[1,2,4,5,6,7,13,15,53],"terms":12004,"scale":80640,"constraints":[]},
{"name":"g53-pattern-91","g":53,"weights":[1,2,4,5,6,8,9,18,53],"terms":11724,"scale":40320,"constraints":[77]},
{"name":"g53-pattern-92","g":53,"weights":[1,2,4,5,6,8,11,16,53],"terms":11774,"scale":51840,"constraints":[95]},
{"name":"g53-pattern-93","g":53,"weights":[1,2,4,5,6,8,12,15,53],"terms":11698,"scale":20160,"constraints":[169,205]},
{"name":"g53-pattern-94","g":53,"weights":[1,2,4,5,6,8,13,14,53],"terms":11866,"scale":51840,"constraints":[73]},
{"name":"g53-pattern-95","g":53,"weights":[1,2,4,5,6,9,10,16,53],"terms":11785,"scale":40320,"constraints":[45]},
{"name":"g53-pattern-96","g":53,"weights":[1,2,4,5,6,9,11,15,53],"terms":11905,"scale":80640,"constraints":[]},
{"name":"g53-pattern-97","g":53,"weights":[1,2,4,5,6,9,12,14,53],"terms":11777,"scale":51840,"constraints":[41]},
{"name":"g53-pattern-98","g":53,"weights":[1,2,4,5,6,10,11,14,53],"terms":11805,"scale":51840,"constraints":[73]},
{"name":"g53-pattern-99","g":53,"weights":[1,2,4,5,6,10,12,13,53],"terms":11770,"scale":51840,"constraints":[137]},
{"name":"g53-pattern-100","g":53,"weights":[1,2,4,5,7,8,9,17,53],"terms":12034,"scale":80640,"constraints":[]},
{"name":"g53-pattern-101","g":53,"weights":[1,2,4,5,7,8,10,16,53],"terms":11770,"scale":40320,"constraints":[27]},
{"name":"g53-pattern-102","g":53,"weights":[1,2,4,5,7,8,11,15,53],"terms":11978,"scale":80640,"constraints":[]},
{"name":"g53-pattern-103","g":53,"weights":[1,2,4,5,7,8,12,14,53],"terms":11761,"scale":40320,"constraints":[27]},
{"name":"g53-pattern-104","g":53,"weights":[1,2,4,5,7,9,10,15,53],"terms":11907,"scale":80640,"constraints":[]},
{"name":"g53-pattern-105","g":53,"weights":[1,2,4,5,7,9,11,14,53],"terms":11915,"scale":80640,"constraints":[]},
{"name":"g53-pattern-106","g":53,"weights":[1,2,4,5,7,9,12,13,53],"terms":11995,"scale":80640,"constraints":[]},
{"name":"g53-pattern-107","g":53,"weights":[1,2,4,5,7,10,11,13,53],"terms":11992,"scale":80640,"constraints":[]},
{"name":"g53-pattern-108","g":53,"weights":[1,2,4,5,8,9,10,14,53],"terms":11780,"scale":51840,"constraints":[41]},
{"name":"g53-pattern-109","g":53,"weights":[1,2,4,5,8,9,11,13,53],"terms":12009,"scale":80640,"constraints":[]},
{"name":"g53-pattern-110","g":53,"weights":[1,2,4,5,8,10,11,12,53],"terms":11761,"scale":40320,"constraints":[77]},
{"name":"g53-pattern-111","g":53,"weights":[1,2,4,6,7,8,9,16,53],"terms":11778,"scale":40320,"constraints":[83]},
{"name":"g53-pattern-112","g":53,"weights":[1,2,4,6,7,8,11,14,53],"terms":11777,"scale":51840,"constraints":[81]},
{"name":"g53-pattern-113","g":53,"weights":[1,2,4,6,7,8,12,13,53],"terms":11780,"scale":40320,"constraints":[153]},
{"name":"g53-pattern-114","g":53,"weights":[1,2,4,6,7,9,10,14,53],"terms":11808,"scale":40320,"constraints":[51]},
{"name":"g53-pattern-115","g":53,"weights":[1,2,4,6,7,9,11,13,53],"terms":12016,"scale":80640,"constraints":[]},
{"name":"g53-pattern-116","g":53,"weights":[1,2,4,6,7,10,11,12,53],"terms":11800,"scale":40320,"constraints":[85]},
{"name":"g53-pattern-117","g":53,"weights":[1,2,4,6,8,9,11,12,53],"terms":11743,"scale":40320,"constraints":[107]},
{"name":"g53-pattern-118","g":53,"weights":[1,2,4,7,8,9,10,12,53],"terms":11717,"scale":29952,"constraints":[43,107]},
{"name":"g53-pattern-119","g":53,"weights":[1,2,5,6,7,8,9,15,53],"terms":11846,"scale":80640,"constraints":[]},
{"name":"g53-pattern-120","g":53,"weights":[1,2,5,6,7,8,10,14,53],"terms":11691,"scale":40320,"constraints":[23]},
{"name":"g53-pattern-121","g":53,"weights":[1,2,5,6,7,8,11,13,53],"terms":11992,"scale":80640,"constraints":[]},
{"name":"g53-pattern-122","g":53,"weights":[1,2,5,6,7,9,10,13,53],"terms":11890,"scale":80640,"constraints":[]},
{"name":"g53-pattern-123","g":53,"weights":[1,2,5,6,7,9,11,12,53],"terms":11942,"scale":80640,"constraints":[]},
{"name":"g53-pattern-124","g":53,"weights":[1,2,5,6,8,9,10,12,53],"terms":11696,"scale":51840,"constraints":[37]},
{"name":"g53-pattern-125","g":53,"weights":[1,2,5,7,8,9,10,11,53],"terms":11870,"scale":80640,"constraints":[]},
{"name":"g53-pattern-126","g":53,"weights":[1,3,4,5,6,7,8,19,53],"terms":11881,"scale":80640,"constraints":[]},
{"name":"g53-pattern-127","g":53,"weights":[1,3,4,5,6,7,9,18,53],"terms":11731,"scale":80640,"constraints":[]},
{"name":"g53-pattern-128","g":53,"weights":[1,3,4,5,6,7,10,17,53],"terms":11830,"scale":80640,"constraints":[]},
{"name":"g53-pattern-129","g":53,"weights":[1,3,4,5,6,7,11,16,53],"terms":11864,"scale":80640,"constraints":[]},
{"name":"g53-pattern-130","g":53,"weights":[1,3,4,5,6,7,12,15,53],"terms":11717,"scale":51840,"constraints":[44]},
{"name":"g53-pattern-131","g":53,"weights":[1,3,4,5,6,7,13,14,53],"terms":11847,"scale":80640,"constraints":[]},
{"name":"g53-pattern-132","g":53,"weights":[1,3,4,5,6,8,9,17,53],"terms":11788,"scale":80640,"constraints":[]},
{"name":"g53-pattern-133","g":53,"weights":[1,3,4,5,6,8,10,16,53],"terms":11605,"scale":51840,"constraints":[11]},
{"name":"g53-pattern-134","g":53,"weights":[1,3,4,5,6,8,11,15,53],"terms":11835,"scale":80640,"constraints":[]},
{"name":"g53-pattern-135","g":53,"weights":[1,3,4,5,6,8,12,14,53],"terms":11532,"scale":34560,"constraints":[7,11]},
{"name":"g53-pattern-136","g":53,"weights":[1,3,4,5,6,9,10,15,53],"terms":11623,"scale":80640,"constraints":[]},
{"name":"g53-pattern-137","g":53,"weights":[1,3,4,5,6,9,11,14,53],"terms":11887,"scale":80640,"constraints":[]},
{"name":"g53-pattern-138","g":53,"weights":[1,3,4,5,6,9,12,13,53],"terms":11737,"scale":80640,"constraints":[]},
{"name":"g53-pattern-139","g":53,"weights":[1,3,4,5,6,10,11,13,53],"terms":11922,"scale":80640,"constraints":[]},
{"name":"g53-pattern-140","g":53,"weights":[1,3,4,5,7,8,9,16,53],"terms":11798,"scale":80640,"constraints":[]},
{"name":"g53-pattern-141","g":53,"weights":[1,3,4,5,7,8,10,15,53],"terms":11784,"scale":80640,"constraints":[]},
{"name":"g53-pattern-142","g":53,"weights":[1,3,4,5,7,8,11,14,53],"terms":11797,"scale":80640,"constraints":[]},
{"name":"g53-pattern-143","g":53,"weights":[1,3,4,5,7,8,12,13,53],"terms":11846,"scale":80640,"constraints":[]},
{"name":"g53-pattern-144","g":53,"weights":[1,3,4,5,7,9,10,14,53],"terms":11836,"scale":80640,"constraints":[]},
{"name":"g53-pattern-145","g":53,"weights":[1,3,4,5,7,9,11,13,53],"terms":11945,"scale":80640,"constraints":[]},
{"name":"g53-pattern-146","g":53,"weights":[1,3,4,5,7,10,11,12,53],"terms":11881,"scale":80640,"constraints":[]},
{"name":"g53-pattern-147","g":53,"weights":[1,3,4,5,8,9,10,13,53],"terms":11814,"scale":80640,"constraints":[]},
{"name":"g53-pattern-148","g":53,"weights":[1,3,4,5,8,9,11,12,53],"terms":11782,"scale":80640,"constraints":[]},
{"name":"g53-pattern-149","g":53,"weights":[1,3,4,6,7,8,9,15,53],"terms":11779,"scale":80640,"constraints":[]},
{"name":"g53-pattern-150","g":53,"weights":[1,3,4,6,7,8,10,14,53],"terms":11598,"scale":51840,"constraints":[19]},
{"name":"g53-pattern-151","g":53,"weights":[1,3,4,6,7,8,11,13,53],"terms":11896,"scale":80640,"constraints":[]},
{"name":"g53-pattern-152","g":53,"weights":[1,3,4,6,7,9,10,13,53],"terms":11829,"scale":80640,"constraints":[]},
{"name":"g53-pattern-153","g":53,"weights":[1,3,4,6,7,9,11,12,53],"terms":11765,"scale":80640,"constraints":[]},
{"name":"g53-pattern-154","g":53,"weights":[1,3,4,6,8,9,10,12,53],"terms":11466,"scale":51840,"constraints":[35]},
{"name":"g53-pattern-155","g":53,"weights":[1,3,4,7,8,9,10,11,53],"terms":11836,"scale":80640,"constraints":[]},
{"name":"g53-pattern-156","g":53,"weights":[1,3,5,6,7,8,9,14,53],"terms":11791,"scale":80640,"constraints":[]},
{"name":"g53-pattern-157","g":53,"weights":[1,3,5,6,7,8,10,13,53],"terms":11852,"scale":80640,"constraints":[]},
{"name":"g53-pattern-158","g":53,"weights":[1,3,5,6,7,8,11,12,53],"terms":11849,"scale":80640,"constraints":[]},
{"name":"g53-pattern-159","g":53,"weights":[1,3,5,6,7,9,10,12,53],"terms":11731,"scale":80640,"constraints":[]},
{"name":"g53-pattern-160","g":53,"weights":[1,3,5,6,8,9,10,11,53],"terms":11830,"scale":80640,"constraints":[]},
{"name":"g53-pattern-161","g":53,"weights":[1,4,5,6,7,8,9,13,53],"terms":11740,"scale":80640,"constraints":[]},
{"name":"g53-pattern-162","g":53,"weights":[1,4,5,6,7,8,10,12,53],"terms":11330,"scale":51840,"constraints":[21]},
{"name":"g53-pattern-163","g":53,"weights":[1,4,5,6,7,9,10,11,53],"terms":11704,"scale":80640,"constraints":[]},
{"name":"g53-pattern-164","g":53,"weights":[2,3,4,5,6,7,8,18,53],"terms":11344,"scale":51840,"constraints":[42]},
{"name":"g53-pattern-165","g":53,"weights":[2,3,4,5,6,7,9,17,53],"terms":11596,"scale":80640,"constraints":[]},
{"name":"g53-pattern-166","g":53,"weights":[2,3,4,5,6,7,10,16,53],"terms":11383,"scale":51840,"constraints":[42]},
{"name":"g53-pattern-167","g":53,"weights":[2,3,4,5,6,7,11,15,53],"terms":11576,"scale":80640,"constraints":[]},
{"name":"g53-pattern-168","g":53,"weights":[2,3,4,5,6,7,12,14,53],"terms":11297,"scale":51840,"constraints":[42]},
{"name":"g53-pattern-169","g":53,"weights":[2,3,4,5,6,8,9,16,53],"terms":11263,"scale":51840,"constraints":[74]},
{"name":"g53-pattern-170","g":53,"weights":[2,3,4,5,6,8,11,14,53],"terms":11394,"scale":40320,"constraints":[75]},
{"name":"g53-pattern-171","g":53,"weights":[2,3,4,5,6,8,12,13,53],"terms":11360,"scale":40320,"constraints":[139]},
{"name":"g53-pattern-172","g":53,"weights":[2,3,4,5,6,9,10,14,53],"terms":11354,"scale":51840,"constraints":[42]},
{"name":"g53-pattern-173","g":53,"weights":[2,3,4,5,6,9,11,13,53],"terms":11558,"scale":80640,"constraints":[]},
{"name":"g53-pattern-174","g":53,"weights":[2,3,4,5,6,10,11,12,53],"terms":11272,"scale":40320,"constraints":[75]},
{"name":"g53-pattern-175","g":53,"weights":[2,3,4,5,7,8,9,15,53],"terms":11532,"scale":80640,"constraints":[]},
{"name":"g53-pattern-176","g":53,"weights":[2,3,4,5,7,8,10,14,53],"terms":11320,"scale":51840,"constraints":[26]},
{"name":"g53-pattern-177","g":53,"weights":[2,3,4,5,7,8,11,13,53],"terms":11607,"scale":80640,"constraints":[]},
{"name":"g53-pattern-178","g":53,"weights":[2,3,4,5,7,9,10,13,53],"terms":11621,"scale":80640,"constraints":[]},
{"name":"g53-pattern-179","g":53,"weights":[2,3,4,5,7,9,11,12,53],"terms":11521,"scale":80640,"constraints":[]},
{"name":"g53-pattern-180","g":53,"weights":[2,3,4,5,8,9,10,12,53],"terms":11262,"scale":51840,"constraints":[42]},
{"name":"g53-pattern-181","g":53,"weights":[2,3,4,6,7,8,9,14,53],"terms":11323,"scale":40320,"constraints":[83]},
{"name":"g53-pattern-182","g":53,"weights":[2,3,4,6,7,8,11,12,53],"terms":11341,"scale":51840,"constraints":[82]},
{"name":"g53-pattern-183","g":53,"weights":[2,3,4,6,7,9,10,12,53],"terms":11288,"scale":51840,"constraints":[50]},
{"name":"g53-pattern-184","g":53,"weights":[2,3,5,6,7,8,9,13,53],"terms":11450,"scale":80640,"constraints":[]},
{"name":"g53-pattern-185","g":53,"weights":[2,3,5,6,7,8,10,12,53],"terms":11235,"scale":40320,"constraints":[23]},
{"name":"g53-pattern-186","g":53,"weights":[2,3,5,6,7,9,10,11,53],"terms":11454,"scale":80640,"constraints":[]},
{"name":"g53-pattern-187","g":53,"weights":[2,4,5,6,7,8,9,12,53],"terms":10846,"scale":51840,"constraints":[84]},
{"name":"g53-pattern-188","g":53,"weights":[3,4,5,6,7,8,9,11,53],"terms":11002,"scale":80640,"constraints":[]},
{"name":"g53-ten-block-1","g":53,"weights":[1,2,3,4,5,6,7,8,17,53],"terms":25056,"scale":725760,"constraints":[]},
{"name":"g53-ten-block-2","g":53,"weights":[1,2,3,4,5,6,7,9,16,53],"terms":25059,"scale":725760,"constraints":[]},
{"name":"g53-ten-block-3","g":53,"weights":[1,2,3,4,5,6,7,10,15,53],"terms":24974,"scale":725760,"constraints":[]},
{"name":"g53-ten-block-4","g":53,"weights":[1,2,3,4,5,6,7,11,14,53],"terms":25071,"scale":725760,"constraints":[]},
{"name":"g53-ten-block-5","g":53,"weights":[1,2,3,4,5,6,7,12,13,53],"terms":24984,"scale":725760,"constraints":[]},
{"name":"g53-ten-block-6","g":53,"weights":[1,2,3,4,5,6,8,9,15,53],"terms":24985,"scale":725760,"constraints":[]},
{"name":"g53-ten-block-7","g":53,"weights":[1,2,3,4,5,6,8,10,14,53],"terms":24762,"scale":423360,"constraints":[21]},
{"name":"g53-ten-block-8","g":53,"weights":[1,2,3,4,5,6,8,11,13,53],"terms":25151,"scale":725760,"constraints":[]},
{"name":"g53-ten-block-9","g":53,"weights":[1,2,3,4,5,6,9,10,13,53],"terms":25031,"scale":725760,"constraints":[]},
{"name":"g53-ten-block-10","g":53,"weights":[1,2,3,4,5,6,9,11,12,53],"terms":24982,"scale":725760,"constraints":[]},
{"name":"g53-ten-block-11","g":53,"weights":[1,2,3,4,5,7,8,9,14,53],"terms":25015,"scale":725760,"constraints":[]},
{"name":"g53-ten-block-12","g":53,"weights":[1,2,3,4,5,7,8,10,13,53],"terms":25060,"scale":725760,"constraints":[]},
{"name":"g53-ten-block-13","g":53,"weights":[1,2,3,4,5,7,8,11,12,53],"terms":24995,"scale":725760,"constraints":[]},
{"name":"g53-ten-block-14","g":53,"weights":[1,2,3,4,5,7,9,10,12,53],"terms":24999,"scale":725760,"constraints":[]},
{"name":"g53-ten-block-15","g":53,"weights":[1,2,3,4,5,8,9,10,11,53],"terms":25046,"scale":725760,"constraints":[]},
{"name":"g53-ten-block-16","g":53,"weights":[1,2,3,4,6,7,8,9,13,53],"terms":25030,"scale":725760,"constraints":[]},
{"name":"g53-ten-block-17","g":53,"weights":[1,2,3,4,6,7,8,10,12,53],"terms":24749,"scale":423360,"constraints":[37]},
{"name":"g53-ten-block-18","g":53,"weights":[1,2,3,4,6,7,9,10,11,53],"terms":24966,"scale":725760,"constraints":[]},
{"name":"g53-ten-block-19","g":53,"weights":[1,2,3,5,6,7,8,9,12,53],"terms":24969,"scale":725760,"constraints":[]},
{"name":"g53-ten-block-20","g":53,"weights":[1,2,3,5,6,7,8,10,11,53],"terms":25040,"scale":725760,"constraints":[]},
{"name":"g53-ten-block-21","g":53,"weights":[1,2,4,5,6,7,8,9,11,53],"terms":25063,"scale":725760,"constraints":[]},
{"name":"g53-ten-block-22","g":53,"weights":[1,3,4,5,6,7,8,9,10,53],"terms":24774,"scale":725760,"constraints":[]}
];
function* strict(r,n,a=1) {
  if(n===1) { if(r>=a) yield [r]; return; }
  for(let i=a;n*i+n*(n-1)/2<=r;i++) for(const p of strict(r-i,n-1,i+1)) yield [i,...p];
}
function verify(read,report,fullCyclic=false) {
  const pending=new Map(cases.map(c=>[c.weights.join(","),c.name]));
  if(pending.size!==cases.length) throw Error("duplicate fixture");
  if([...strict(53,10)].length) throw Error("unhandled attaching arity");
  const g=53;
  for(let k=8;k<=9;k++) {
    let uniform=0, exact=0;
    for(const p of strict(g,k)) {
      const set=new Set(p);
      if(k===8&&p.some(d=>[2,3,4,5].every(j=>set.has(j*d)))) {uniform++;continue;}
      const key=[...p,g].join(",");
      if(!pending.delete(key)) throw Error("missing attaching list "+key);
      exact++;
    }
    report({ordinaryTotal:g,ordinaryArity:k,uniform,exact});
  }
  if(pending.size) throw Error("unused fixtures");
  let cuts=0,singletons=0,terms=0;
  for(const c of cases) {
    const k=c.weights.length;
    const result=replay({...c,certs:decode(read(c.name+".txt").trim()),fullCyclic});
    if(result.proper!==2**(k-1)-1-k||result.singletons!==k||result.terms!==c.terms||BigInt(result.orderCount)*2n!==BigInt(c.scale)) throw Error("unexpected counts "+c.name);
    cuts+=result.proper;singletons+=result.singletons;terms+=result.terms;
    report({name:c.name,...result});
  }
  report({certificates:cases.length,cuts,singletons,terms});
}

verify(name=>readFileSync(new URL("certificates/"+name,import.meta.url),"utf8"),obj=>console.log(JSON.stringify(obj)),process.argv.includes("--full-cyclic"));
