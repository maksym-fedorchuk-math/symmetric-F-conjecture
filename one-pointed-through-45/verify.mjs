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




const cases=[
  {
    "name": "g44-1",
    "g": 44,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      8,
      13,
      44
    ],
    "terms": 9772,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g44-2",
    "g": 44,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      9,
      12,
      44
    ],
    "terms": 9624,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g44-3",
    "g": 44,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      10,
      11,
      44
    ],
    "terms": 9746,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g44-4",
    "g": 44,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      8,
      9,
      11,
      44
    ],
    "terms": 9699,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g44-5",
    "g": 44,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      8,
      9,
      10,
      44
    ],
    "terms": 9757,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g44-6",
    "g": 44,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      8,
      12,
      44
    ],
    "terms": 9713,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g44-7",
    "g": 44,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      9,
      11,
      44
    ],
    "terms": 9848,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g44-8",
    "g": 44,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      8,
      9,
      10,
      44
    ],
    "terms": 9713,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g44-9",
    "g": 44,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      8,
      11,
      44
    ],
    "terms": 9761,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g44-10",
    "g": 44,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      9,
      10,
      44
    ],
    "terms": 9751,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g44-11",
    "g": 44,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      7,
      8,
      10,
      44
    ],
    "terms": 9704,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g44-12",
    "g": 44,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      7,
      8,
      9,
      44
    ],
    "terms": 9267,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g45-1",
    "g": 45,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      8,
      14,
      45
    ],
    "terms": 9903,
    "scale": 51840,
    "constraints": [
      37
    ]
  },
  {
    "name": "g45-2",
    "g": 45,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      9,
      13,
      45
    ],
    "terms": 10075,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g45-3",
    "g": 45,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      10,
      12,
      45
    ],
    "terms": 9868,
    "scale": 51840,
    "constraints": [
      37
    ]
  },
  {
    "name": "g45-4",
    "g": 45,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      8,
      9,
      12,
      45
    ],
    "terms": 9721,
    "scale": 34560,
    "constraints": [
      69,
      101
    ]
  },
  {
    "name": "g45-5",
    "g": 45,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      8,
      9,
      11,
      45
    ],
    "terms": 10096,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g45-6",
    "g": 45,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      8,
      13,
      45
    ],
    "terms": 10104,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g45-7",
    "g": 45,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      9,
      12,
      45
    ],
    "terms": 9946,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g45-8",
    "g": 45,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      10,
      11,
      45
    ],
    "terms": 10086,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g45-9",
    "g": 45,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      8,
      9,
      11,
      45
    ],
    "terms": 10021,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g45-10",
    "g": 45,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      8,
      9,
      10,
      45
    ],
    "terms": 10035,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g45-11",
    "g": 45,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      8,
      12,
      45
    ],
    "terms": 9857,
    "scale": 36288,
    "constraints": [
      41,
      237
    ]
  },
  {
    "name": "g45-12",
    "g": 45,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      9,
      11,
      45
    ],
    "terms": 10086,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g45-13",
    "g": 45,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      7,
      8,
      11,
      45
    ],
    "terms": 10020,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g45-14",
    "g": 45,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      7,
      9,
      10,
      45
    ],
    "terms": 9903,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g45-ten-block",
    "g": 45,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      8,
      9,
      45
    ],
    "terms": 20941,
    "scale": 725760,
    "constraints": []
  }
];
function* strict(r,n,a=1) {
  if(n===1) { if(r>=a) yield [r]; return; }
  for(let i=a;n*i+n*(n-1)/2<=r;i++) for(const p of strict(r-i,n-1,i+1)) yield [i,...p];
}
function verify(read,report,fullCyclic=false) {
  const pending=new Map(cases.map(c=>[c.weights.join(","),c.name]));
  if(pending.size!==cases.length) throw Error("duplicate fixture");
  for(let g=44;g<=45;g++) for(let k=8;k<=9;k++) {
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
