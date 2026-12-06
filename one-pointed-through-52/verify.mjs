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
  {
    "name": "g52-pattern-1",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      8,
      21,
      52
    ],
    "terms": 11552,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-2",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      9,
      20,
      52
    ],
    "terms": 11618,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-3",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      10,
      19,
      52
    ],
    "terms": 11646,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-4",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      11,
      18,
      52
    ],
    "terms": 11587,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-5",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      12,
      17,
      52
    ],
    "terms": 11599,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-6",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      13,
      16,
      52
    ],
    "terms": 11667,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-7",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      14,
      15,
      52
    ],
    "terms": 11578,
    "scale": 51840,
    "constraints": [
      63
    ]
  },
  {
    "name": "g52-pattern-8",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      8,
      9,
      19,
      52
    ],
    "terms": 11598,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-9",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      8,
      11,
      17,
      52
    ],
    "terms": 11624,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-10",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      8,
      12,
      16,
      52
    ],
    "terms": 11250,
    "scale": 51840,
    "constraints": [
      250
    ]
  },
  {
    "name": "g52-pattern-11",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      8,
      13,
      15,
      52
    ],
    "terms": 11571,
    "scale": 51840,
    "constraints": [
      56
    ]
  },
  {
    "name": "g52-pattern-12",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      9,
      10,
      17,
      52
    ],
    "terms": 11714,
    "scale": 51840,
    "constraints": [
      95
    ]
  },
  {
    "name": "g52-pattern-13",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      9,
      11,
      16,
      52
    ],
    "terms": 11592,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-14",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      9,
      13,
      14,
      52
    ],
    "terms": 11529,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-15",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      10,
      11,
      15,
      52
    ],
    "terms": 11640,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-16",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      10,
      12,
      14,
      52
    ],
    "terms": 11400,
    "scale": 51840,
    "constraints": [
      250
    ]
  },
  {
    "name": "g52-pattern-17",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      11,
      12,
      13,
      52
    ],
    "terms": 11542,
    "scale": 51840,
    "constraints": [
      28
    ]
  },
  {
    "name": "g52-pattern-18",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      8,
      9,
      18,
      52
    ],
    "terms": 11630,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-19",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      8,
      10,
      17,
      52
    ],
    "terms": 11641,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-20",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      8,
      11,
      16,
      52
    ],
    "terms": 11621,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-21",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      8,
      12,
      15,
      52
    ],
    "terms": 11564,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-22",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      8,
      13,
      14,
      52
    ],
    "terms": 11547,
    "scale": 51840,
    "constraints": [
      175
    ]
  },
  {
    "name": "g52-pattern-23",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      9,
      10,
      16,
      52
    ],
    "terms": 11630,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-24",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      9,
      11,
      15,
      52
    ],
    "terms": 11718,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-25",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      9,
      12,
      14,
      52
    ],
    "terms": 11525,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-26",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      10,
      11,
      14,
      52
    ],
    "terms": 11637,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-27",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      10,
      12,
      13,
      52
    ],
    "terms": 11570,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-28",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      8,
      9,
      10,
      15,
      52
    ],
    "terms": 11555,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-29",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      8,
      9,
      11,
      14,
      52
    ],
    "terms": 11583,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-30",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      8,
      9,
      12,
      13,
      52
    ],
    "terms": 11492,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-31",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      8,
      10,
      11,
      13,
      52
    ],
    "terms": 11586,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-32",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      9,
      10,
      11,
      12,
      52
    ],
    "terms": 11554,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-33",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      8,
      20,
      52
    ],
    "terms": 11617,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-34",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      9,
      19,
      52
    ],
    "terms": 11742,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-35",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      10,
      18,
      52
    ],
    "terms": 11608,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-36",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      11,
      17,
      52
    ],
    "terms": 11794,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-37",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      12,
      16,
      52
    ],
    "terms": 11537,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-38",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      13,
      15,
      52
    ],
    "terms": 11661,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-39",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      8,
      9,
      18,
      52
    ],
    "terms": 11525,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-40",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      8,
      10,
      17,
      52
    ],
    "terms": 11665,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-41",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      8,
      11,
      16,
      52
    ],
    "terms": 11590,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-42",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      8,
      12,
      15,
      52
    ],
    "terms": 11478,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-43",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      8,
      13,
      14,
      52
    ],
    "terms": 11572,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-44",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      9,
      10,
      16,
      52
    ],
    "terms": 11635,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-45",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      9,
      11,
      15,
      52
    ],
    "terms": 11596,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-46",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      9,
      12,
      14,
      52
    ],
    "terms": 11519,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-47",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      10,
      11,
      14,
      52
    ],
    "terms": 11644,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-48",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      10,
      12,
      13,
      52
    ],
    "terms": 11547,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-49",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      8,
      9,
      17,
      52
    ],
    "terms": 11808,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-50",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      8,
      10,
      16,
      52
    ],
    "terms": 11592,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-51",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      8,
      11,
      15,
      52
    ],
    "terms": 11761,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-52",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      8,
      12,
      14,
      52
    ],
    "terms": 11648,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-53",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      9,
      10,
      15,
      52
    ],
    "terms": 11678,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-54",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      9,
      11,
      14,
      52
    ],
    "terms": 11743,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-55",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      9,
      12,
      13,
      52
    ],
    "terms": 11723,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-56",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      10,
      11,
      13,
      52
    ],
    "terms": 11743,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-57",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      8,
      9,
      10,
      14,
      52
    ],
    "terms": 11591,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-58",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      8,
      9,
      11,
      13,
      52
    ],
    "terms": 11682,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-59",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      8,
      10,
      11,
      12,
      52
    ],
    "terms": 11622,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-60",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      6,
      7,
      8,
      9,
      16,
      52
    ],
    "terms": 11514,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-61",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      6,
      7,
      8,
      10,
      15,
      52
    ],
    "terms": 11579,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-62",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      6,
      7,
      8,
      11,
      14,
      52
    ],
    "terms": 11636,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-63",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      6,
      7,
      8,
      12,
      13,
      52
    ],
    "terms": 11523,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-64",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      6,
      7,
      9,
      10,
      14,
      52
    ],
    "terms": 11566,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-65",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      6,
      7,
      9,
      11,
      13,
      52
    ],
    "terms": 11640,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-66",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      6,
      7,
      10,
      11,
      12,
      52
    ],
    "terms": 11588,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-67",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      6,
      8,
      9,
      10,
      13,
      52
    ],
    "terms": 11584,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-68",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      6,
      8,
      9,
      11,
      12,
      52
    ],
    "terms": 11495,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-69",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      7,
      8,
      9,
      10,
      12,
      52
    ],
    "terms": 11621,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-70",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      8,
      19,
      52
    ],
    "terms": 11611,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-71",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      9,
      18,
      52
    ],
    "terms": 11527,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-72",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      10,
      17,
      52
    ],
    "terms": 11659,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-73",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      11,
      16,
      52
    ],
    "terms": 11612,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-74",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      12,
      15,
      52
    ],
    "terms": 11550,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-75",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      13,
      14,
      52
    ],
    "terms": 11580,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-76",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      8,
      9,
      17,
      52
    ],
    "terms": 11664,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-77",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      8,
      11,
      15,
      52
    ],
    "terms": 11642,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-78",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      8,
      12,
      14,
      52
    ],
    "terms": 11371,
    "scale": 51840,
    "constraints": [
      246
    ]
  },
  {
    "name": "g52-pattern-79",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      9,
      10,
      15,
      52
    ],
    "terms": 11423,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-80",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      9,
      11,
      14,
      52
    ],
    "terms": 11653,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-81",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      9,
      12,
      13,
      52
    ],
    "terms": 11531,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-82",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      10,
      11,
      13,
      52
    ],
    "terms": 11615,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-83",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      7,
      8,
      9,
      16,
      52
    ],
    "terms": 11570,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-84",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      7,
      8,
      10,
      15,
      52
    ],
    "terms": 11568,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-85",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      7,
      8,
      11,
      14,
      52
    ],
    "terms": 11658,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-86",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      7,
      8,
      12,
      13,
      52
    ],
    "terms": 11599,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-87",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      7,
      9,
      10,
      14,
      52
    ],
    "terms": 11566,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-88",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      7,
      9,
      11,
      13,
      52
    ],
    "terms": 11707,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-89",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      7,
      10,
      11,
      12,
      52
    ],
    "terms": 11619,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-90",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      8,
      9,
      10,
      13,
      52
    ],
    "terms": 11537,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-91",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      8,
      9,
      11,
      12,
      52
    ],
    "terms": 11587,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-92",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      6,
      7,
      8,
      9,
      15,
      52
    ],
    "terms": 11554,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-93",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      6,
      7,
      8,
      11,
      13,
      52
    ],
    "terms": 11604,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-94",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      6,
      7,
      9,
      10,
      13,
      52
    ],
    "terms": 11639,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-95",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      6,
      7,
      9,
      11,
      12,
      52
    ],
    "terms": 11593,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-96",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      7,
      8,
      9,
      10,
      11,
      52
    ],
    "terms": 11618,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-97",
    "g": 52,
    "weights": [
      1,
      2,
      5,
      6,
      7,
      8,
      9,
      14,
      52
    ],
    "terms": 11551,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-98",
    "g": 52,
    "weights": [
      1,
      2,
      5,
      6,
      7,
      8,
      10,
      13,
      52
    ],
    "terms": 11525,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-99",
    "g": 52,
    "weights": [
      1,
      2,
      5,
      6,
      7,
      8,
      11,
      12,
      52
    ],
    "terms": 11512,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-100",
    "g": 52,
    "weights": [
      1,
      2,
      5,
      6,
      7,
      9,
      10,
      12,
      52
    ],
    "terms": 11537,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-101",
    "g": 52,
    "weights": [
      1,
      2,
      5,
      6,
      8,
      9,
      10,
      11,
      52
    ],
    "terms": 11559,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-102",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      7,
      8,
      18,
      52
    ],
    "terms": 11479,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-103",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      7,
      9,
      17,
      52
    ],
    "terms": 11662,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-104",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      7,
      10,
      16,
      52
    ],
    "terms": 11517,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-105",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      7,
      11,
      15,
      52
    ],
    "terms": 11582,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-106",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      7,
      12,
      14,
      52
    ],
    "terms": 11435,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-107",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      8,
      9,
      16,
      52
    ],
    "terms": 11402,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-108",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      8,
      10,
      15,
      52
    ],
    "terms": 11387,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-109",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      8,
      11,
      14,
      52
    ],
    "terms": 11543,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-110",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      8,
      12,
      13,
      52
    ],
    "terms": 11371,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-111",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      9,
      10,
      14,
      52
    ],
    "terms": 11432,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-112",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      9,
      11,
      13,
      52
    ],
    "terms": 11563,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-113",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      10,
      11,
      12,
      52
    ],
    "terms": 11447,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-114",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      5,
      7,
      8,
      9,
      15,
      52
    ],
    "terms": 11547,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-115",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      5,
      7,
      8,
      10,
      14,
      52
    ],
    "terms": 11510,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-116",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      5,
      7,
      8,
      11,
      13,
      52
    ],
    "terms": 11585,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-117",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      5,
      7,
      9,
      10,
      13,
      52
    ],
    "terms": 11575,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-118",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      5,
      7,
      9,
      11,
      12,
      52
    ],
    "terms": 11593,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-119",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      5,
      8,
      9,
      10,
      12,
      52
    ],
    "terms": 11404,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-120",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      6,
      7,
      8,
      9,
      14,
      52
    ],
    "terms": 11441,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-121",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      6,
      7,
      8,
      10,
      13,
      52
    ],
    "terms": 11495,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-122",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      6,
      7,
      8,
      11,
      12,
      52
    ],
    "terms": 11457,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-123",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      6,
      7,
      9,
      10,
      12,
      52
    ],
    "terms": 11342,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-124",
    "g": 52,
    "weights": [
      1,
      3,
      4,
      6,
      8,
      9,
      10,
      11,
      52
    ],
    "terms": 11485,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-125",
    "g": 52,
    "weights": [
      1,
      3,
      5,
      6,
      7,
      8,
      9,
      13,
      52
    ],
    "terms": 11590,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-126",
    "g": 52,
    "weights": [
      1,
      3,
      5,
      6,
      7,
      8,
      10,
      12,
      52
    ],
    "terms": 11453,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-127",
    "g": 52,
    "weights": [
      1,
      3,
      5,
      6,
      7,
      9,
      10,
      11,
      52
    ],
    "terms": 11580,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-128",
    "g": 52,
    "weights": [
      1,
      4,
      5,
      6,
      7,
      8,
      9,
      12,
      52
    ],
    "terms": 11220,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-129",
    "g": 52,
    "weights": [
      1,
      4,
      5,
      6,
      7,
      8,
      10,
      11,
      52
    ],
    "terms": 11311,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-130",
    "g": 52,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      7,
      8,
      17,
      52
    ],
    "terms": 11246,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-131",
    "g": 52,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      7,
      9,
      16,
      52
    ],
    "terms": 11172,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-132",
    "g": 52,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      7,
      10,
      15,
      52
    ],
    "terms": 11075,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-133",
    "g": 52,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      7,
      11,
      14,
      52
    ],
    "terms": 11163,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-134",
    "g": 52,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      7,
      12,
      13,
      52
    ],
    "terms": 11173,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-135",
    "g": 52,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      8,
      9,
      15,
      52
    ],
    "terms": 11088,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-136",
    "g": 52,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      8,
      11,
      13,
      52
    ],
    "terms": 11235,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-137",
    "g": 52,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      9,
      10,
      13,
      52
    ],
    "terms": 11163,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-138",
    "g": 52,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      9,
      11,
      12,
      52
    ],
    "terms": 11104,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-139",
    "g": 52,
    "weights": [
      2,
      3,
      4,
      5,
      7,
      8,
      9,
      14,
      52
    ],
    "terms": 11230,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-140",
    "g": 52,
    "weights": [
      2,
      3,
      4,
      5,
      7,
      8,
      10,
      13,
      52
    ],
    "terms": 11182,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-141",
    "g": 52,
    "weights": [
      2,
      3,
      4,
      5,
      7,
      8,
      11,
      12,
      52
    ],
    "terms": 11185,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-142",
    "g": 52,
    "weights": [
      2,
      3,
      4,
      5,
      7,
      9,
      10,
      12,
      52
    ],
    "terms": 11161,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-143",
    "g": 52,
    "weights": [
      2,
      3,
      4,
      5,
      8,
      9,
      10,
      11,
      52
    ],
    "terms": 11181,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-144",
    "g": 52,
    "weights": [
      2,
      3,
      4,
      6,
      7,
      8,
      9,
      13,
      52
    ],
    "terms": 11152,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-145",
    "g": 52,
    "weights": [
      2,
      3,
      4,
      6,
      7,
      9,
      10,
      11,
      52
    ],
    "terms": 11220,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-146",
    "g": 52,
    "weights": [
      2,
      3,
      5,
      6,
      7,
      8,
      9,
      12,
      52
    ],
    "terms": 11027,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-147",
    "g": 52,
    "weights": [
      2,
      3,
      5,
      6,
      7,
      8,
      10,
      11,
      52
    ],
    "terms": 11138,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-148",
    "g": 52,
    "weights": [
      2,
      4,
      5,
      6,
      7,
      8,
      9,
      11,
      52
    ],
    "terms": 10817,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-pattern-149",
    "g": 52,
    "weights": [
      3,
      4,
      5,
      6,
      7,
      8,
      9,
      10,
      52
    ],
    "terms": 10633,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g52-ten-block-1",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      8,
      16,
      52
    ],
    "terms": 24354,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g52-ten-block-2",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      9,
      15,
      52
    ],
    "terms": 24520,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g52-ten-block-3",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      10,
      14,
      52
    ],
    "terms": 24367,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g52-ten-block-4",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      11,
      13,
      52
    ],
    "terms": 24574,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g52-ten-block-5",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      8,
      9,
      14,
      52
    ],
    "terms": 24353,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g52-ten-block-6",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      8,
      10,
      13,
      52
    ],
    "terms": 24345,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g52-ten-block-7",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      8,
      11,
      12,
      52
    ],
    "terms": 24332,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g52-ten-block-8",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      9,
      10,
      12,
      52
    ],
    "terms": 24264,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g52-ten-block-9",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      7,
      8,
      9,
      13,
      52
    ],
    "terms": 24605,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g52-ten-block-10",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      7,
      8,
      10,
      12,
      52
    ],
    "terms": 24340,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g52-ten-block-11",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      7,
      9,
      10,
      11,
      52
    ],
    "terms": 24621,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g52-ten-block-12",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      8,
      9,
      12,
      52
    ],
    "terms": 24240,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g52-ten-block-13",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      8,
      10,
      11,
      52
    ],
    "terms": 24421,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g52-ten-block-14",
    "g": 52,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      8,
      9,
      11,
      52
    ],
    "terms": 24529,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g52-ten-block-15",
    "g": 52,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      8,
      9,
      10,
      52
    ],
    "terms": 24386,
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
  if([...strict(52,10)].length) throw Error("unhandled attaching arity");
  const g=52;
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
