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

function replay({weights,scale,certs,constraints=[],diagnostic=null}) {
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
 accumulate([k-1],Array.from({length:k-1},(_,i)=>i));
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
  {
    "name": "g40",
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      8,
      9,
      40
    ],
    "scale": 1680,
    "terms": 8673,
    "parts": 2
  },
  {
    "name": "g41",
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      8,
      9,
      41
    ],
    "scale": 80640,
    "terms": 9116,
    "parts": 2
  },
  {
    "name": "g42-1",
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      8,
      11,
      42
    ],
    "scale": 80640,
    "terms": 9269,
    "parts": 3
  },
  {
    "name": "g42-2",
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      9,
      10,
      42
    ],
    "scale": 80640,
    "terms": 9238,
    "parts": 3
  },
  {
    "name": "g42-3",
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      8,
      10,
      42
    ],
    "scale": 80640,
    "terms": 9249,
    "parts": 3
  },
  {
    "name": "g42-4",
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      8,
      9,
      42
    ],
    "scale": 80640,
    "terms": 9242,
    "parts": 3
  },
  {
    "name": "g43-1",
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      8,
      12,
      43
    ],
    "scale": 51840,
    "terms": 9372,
    "parts": 3,
    "constraints": [
      37
    ],
    "orderCount": "25920"
  },
  {
    "name": "g43-2",
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      9,
      11,
      43
    ],
    "scale": 80640,
    "terms": 9614,
    "parts": 4,
    "constraints": [],
    "orderCount": "40320"
  },
  {
    "name": "g43-3",
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      8,
      11,
      43
    ],
    "scale": 80640,
    "terms": 9651,
    "parts": 4,
    "constraints": [],
    "orderCount": "40320"
  },
  {
    "name": "g43-4",
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      9,
      10,
      43
    ],
    "scale": 80640,
    "terms": 9590,
    "parts": 4,
    "constraints": [],
    "orderCount": "40320"
  },
  {
    "name": "g43-5",
    "weights": [
      1,
      3,
      4,
      5,
      6,
      7,
      8,
      9,
      43
    ],
    "scale": 80640,
    "terms": 9509,
    "parts": 4,
    "constraints": [],
    "orderCount": "40320"
  }
];
const diagnostic = {"cut":37,"values":[0,0,129,288,594,900,1347,1833,2452,3085,3861,4655,5587,6547,7634,8758,10000,11289,12687,14139,15692,17309,19017,20799,22663,24610,26630,28741,30916,33191,35521,37961,40447,43052,45693,48463,51259,54192,57144,60242,63349,66611,69873]};

function* strictLists(total, n, minimum=1) {
  if (n===1) {
    if (total>=minimum) yield [total];
    return;
  }
  for (let a=minimum; n*a+n*(n-1)/2<=total; a++) {
    for (const tail of strictLists(total-a,n-1,a+1)) yield [a,...tail];
  }
}

function verify(readPart, report) {
  const byPattern = new Map(cases.map(c=>[c.weights.slice(0,-1).join(","),c.name]));
  const census = [];
  for(let total=36;total<=43;total++) {
    let uniform=0;
    const specific=[];
    for (const p of strictLists(total,8)) {
      const set=new Set(p);
      if(p.some(d=>[2,3,4,5].every(j=>set.has(j*d)))) uniform++;
      else {
        const name=byPattern.get(p.join(","));
        if(!name) throw Error("missing attaching list: "+p);
        specific.push(name);
      }
    }
    census.push([total,uniform,specific]);
  }
  if(census.flatMap(x=>x[2]).length!==cases.length) throw Error("unused or repeated certificate");
  report({census});
  let cuts=0, singletons=0, terms=0;
  for(const c of cases) {
    const data=Array.from({length:c.parts},(_,i)=>readPart(c,c.name+"-"+(i+1)+".txt").trim()).join("");
    const r=replay({weights:c.weights,scale:c.scale,certs:decode(data),constraints:c.constraints,diagnostic:c.name==="g43-1" ? {...diagnostic,num:41,den:12}:null});
    if(r.terms!==c.terms || r.proper!==246 || r.singletons!==9 || r.orderCount!==(c.orderCount??"40320")) throw Error("unexpected replay totals");
    cuts+=r.proper;
    singletons+=r.singletons;
    terms+=r.terms;
    report(r);
  }
  report({certificates:cases.length,cuts,singletons,terms});
  report({unrestrictedDiagnostic:replay({weights:cases[6].weights,scale:80640,diagnostic:{...diagnostic,num:-1,den:7}})});
  report({restrictedDiagnostic:replay({weights:cases[6].weights,scale:51840,constraints:[37],diagnostic:{...diagnostic,num:41,den:12}})});
}


verify((c,name)=>readFileSync(new URL((c.name.startsWith("g43-")?"":"../one-pointed-through-42/")+"certificates/"+name,import.meta.url),"utf8"),obj=>console.log(JSON.stringify(obj)));
