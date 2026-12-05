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
    "name": "g51-pattern-1",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      8,
      20,
      51
    ],
    "terms": 11287,
    "scale": 51840,
    "constraints": [
      37
    ]
  },
  {
    "name": "g51-pattern-2",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      9,
      19,
      51
    ],
    "terms": 11433,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-3",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      10,
      18,
      51
    ],
    "terms": 11324,
    "scale": 51840,
    "constraints": [
      37
    ]
  },
  {
    "name": "g51-pattern-4",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      11,
      17,
      51
    ],
    "terms": 11444,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-5",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      12,
      16,
      51
    ],
    "terms": 11219,
    "scale": 51840,
    "constraints": [
      37
    ]
  },
  {
    "name": "g51-pattern-6",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      13,
      15,
      51
    ],
    "terms": 11447,
    "scale": 51840,
    "constraints": [
      63
    ]
  },
  {
    "name": "g51-pattern-7",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      8,
      9,
      18,
      51
    ],
    "terms": 11160,
    "scale": 51840,
    "constraints": [
      69
    ]
  },
  {
    "name": "g51-pattern-8",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      8,
      11,
      16,
      51
    ],
    "terms": 11306,
    "scale": 51840,
    "constraints": [
      69
    ]
  },
  {
    "name": "g51-pattern-9",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      8,
      12,
      15,
      51
    ],
    "terms": 11177,
    "scale": 51840,
    "constraints": [
      133
    ]
  },
  {
    "name": "g51-pattern-10",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      8,
      13,
      14,
      51
    ],
    "terms": 11303,
    "scale": 18048,
    "constraints": [
      62,
      71
    ]
  },
  {
    "name": "g51-pattern-11",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      9,
      10,
      16,
      51
    ],
    "terms": 11289,
    "scale": 51840,
    "constraints": [
      37
    ]
  },
  {
    "name": "g51-pattern-12",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      9,
      11,
      15,
      51
    ],
    "terms": 11383,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-13",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      9,
      12,
      14,
      51
    ],
    "terms": 11193,
    "scale": 51840,
    "constraints": [
      37
    ]
  },
  {
    "name": "g51-pattern-14",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      10,
      11,
      14,
      51
    ],
    "terms": 11348,
    "scale": 51840,
    "constraints": [
      69
    ]
  },
  {
    "name": "g51-pattern-15",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      10,
      12,
      13,
      51
    ],
    "terms": 11250,
    "scale": 51840,
    "constraints": [
      133
    ]
  },
  {
    "name": "g51-pattern-16",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      8,
      9,
      17,
      51
    ],
    "terms": 11456,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-17",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      8,
      10,
      16,
      51
    ],
    "terms": 11316,
    "scale": 51840,
    "constraints": [
      21
    ]
  },
  {
    "name": "g51-pattern-18",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      8,
      11,
      15,
      51
    ],
    "terms": 11486,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-19",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      8,
      12,
      14,
      51
    ],
    "terms": 11278,
    "scale": 51840,
    "constraints": [
      21
    ]
  },
  {
    "name": "g51-pattern-20",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      9,
      10,
      15,
      51
    ],
    "terms": 11454,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-21",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      9,
      11,
      14,
      51
    ],
    "terms": 11497,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-22",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      9,
      12,
      13,
      51
    ],
    "terms": 11447,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-23",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      10,
      11,
      13,
      51
    ],
    "terms": 11501,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-24",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      8,
      9,
      10,
      14,
      51
    ],
    "terms": 11291,
    "scale": 51840,
    "constraints": [
      37
    ]
  },
  {
    "name": "g51-pattern-25",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      8,
      9,
      11,
      13,
      51
    ],
    "terms": 11458,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-26",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      8,
      10,
      11,
      12,
      51
    ],
    "terms": 11272,
    "scale": 51840,
    "constraints": [
      69
    ]
  },
  {
    "name": "g51-pattern-27",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      8,
      19,
      51
    ],
    "terms": 11489,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-28",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      9,
      18,
      51
    ],
    "terms": 11330,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-29",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      10,
      17,
      51
    ],
    "terms": 11444,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-30",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      11,
      16,
      51
    ],
    "terms": 11515,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-31",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      12,
      15,
      51
    ],
    "terms": 11372,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-32",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      13,
      14,
      51
    ],
    "terms": 11464,
    "scale": 51840,
    "constraints": [
      63
    ]
  },
  {
    "name": "g51-pattern-33",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      8,
      9,
      17,
      51
    ],
    "terms": 11393,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-34",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      8,
      10,
      16,
      51
    ],
    "terms": 11251,
    "scale": 51840,
    "constraints": [
      13
    ]
  },
  {
    "name": "g51-pattern-35",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      8,
      11,
      15,
      51
    ],
    "terms": 11449,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-36",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      8,
      12,
      14,
      51
    ],
    "terms": 11277,
    "scale": 51840,
    "constraints": [
      13
    ]
  },
  {
    "name": "g51-pattern-37",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      9,
      10,
      15,
      51
    ],
    "terms": 11289,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-38",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      9,
      11,
      14,
      51
    ],
    "terms": 11470,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-39",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      9,
      12,
      13,
      51
    ],
    "terms": 11379,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-40",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      10,
      11,
      13,
      51
    ],
    "terms": 11477,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-41",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      8,
      9,
      16,
      51
    ],
    "terms": 11448,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-42",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      8,
      10,
      15,
      51
    ],
    "terms": 11379,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-43",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      8,
      11,
      14,
      51
    ],
    "terms": 11489,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-44",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      8,
      12,
      13,
      51
    ],
    "terms": 11491,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-45",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      9,
      10,
      14,
      51
    ],
    "terms": 11436,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-46",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      9,
      11,
      13,
      51
    ],
    "terms": 11520,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-47",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      10,
      11,
      12,
      51
    ],
    "terms": 11495,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-48",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      8,
      9,
      10,
      13,
      51
    ],
    "terms": 11496,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-49",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      8,
      9,
      11,
      12,
      51
    ],
    "terms": 11413,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-50",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      6,
      7,
      8,
      9,
      15,
      51
    ],
    "terms": 11396,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-51",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      6,
      7,
      8,
      10,
      14,
      51
    ],
    "terms": 11277,
    "scale": 51840,
    "constraints": [
      21
    ]
  },
  {
    "name": "g51-pattern-52",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      6,
      7,
      8,
      11,
      13,
      51
    ],
    "terms": 11523,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-53",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      6,
      7,
      9,
      10,
      13,
      51
    ],
    "terms": 11430,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-54",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      6,
      7,
      9,
      11,
      12,
      51
    ],
    "terms": 11359,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-55",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      6,
      8,
      9,
      10,
      12,
      51
    ],
    "terms": 11162,
    "scale": 51840,
    "constraints": [
      37
    ]
  },
  {
    "name": "g51-pattern-56",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      7,
      8,
      9,
      10,
      11,
      51
    ],
    "terms": 11469,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-57",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      8,
      18,
      51
    ],
    "terms": 11288,
    "scale": 51840,
    "constraints": [
      41
    ]
  },
  {
    "name": "g51-pattern-58",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      9,
      17,
      51
    ],
    "terms": 11462,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-59",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      10,
      16,
      51
    ],
    "terms": 11301,
    "scale": 51840,
    "constraints": [
      41
    ]
  },
  {
    "name": "g51-pattern-60",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      11,
      15,
      51
    ],
    "terms": 11506,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-61",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      12,
      14,
      51
    ],
    "terms": 11297,
    "scale": 51840,
    "constraints": [
      41
    ]
  },
  {
    "name": "g51-pattern-62",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      8,
      9,
      16,
      51
    ],
    "terms": 11276,
    "scale": 51840,
    "constraints": [
      73
    ]
  },
  {
    "name": "g51-pattern-63",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      8,
      11,
      14,
      51
    ],
    "terms": 11306,
    "scale": 51840,
    "constraints": [
      73
    ]
  },
  {
    "name": "g51-pattern-64",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      8,
      12,
      13,
      51
    ],
    "terms": 11283,
    "scale": 51840,
    "constraints": [
      137
    ]
  },
  {
    "name": "g51-pattern-65",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      9,
      10,
      14,
      51
    ],
    "terms": 11321,
    "scale": 51840,
    "constraints": [
      41
    ]
  },
  {
    "name": "g51-pattern-66",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      9,
      11,
      13,
      51
    ],
    "terms": 11472,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-67",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      10,
      11,
      12,
      51
    ],
    "terms": 11319,
    "scale": 51840,
    "constraints": [
      73
    ]
  },
  {
    "name": "g51-pattern-68",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      5,
      7,
      8,
      9,
      15,
      51
    ],
    "terms": 11459,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-69",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      5,
      7,
      8,
      10,
      14,
      51
    ],
    "terms": 11348,
    "scale": 51840,
    "constraints": [
      25
    ]
  },
  {
    "name": "g51-pattern-70",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      5,
      7,
      8,
      11,
      13,
      51
    ],
    "terms": 11523,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-71",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      5,
      7,
      9,
      10,
      13,
      51
    ],
    "terms": 11514,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-72",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      5,
      7,
      9,
      11,
      12,
      51
    ],
    "terms": 11503,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-73",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      5,
      8,
      9,
      10,
      12,
      51
    ],
    "terms": 11274,
    "scale": 51840,
    "constraints": [
      41
    ]
  },
  {
    "name": "g51-pattern-74",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      6,
      7,
      8,
      9,
      14,
      51
    ],
    "terms": 11271,
    "scale": 40320,
    "constraints": [
      83
    ]
  },
  {
    "name": "g51-pattern-75",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      6,
      7,
      8,
      11,
      12,
      51
    ],
    "terms": 11267,
    "scale": 51840,
    "constraints": [
      81
    ]
  },
  {
    "name": "g51-pattern-76",
    "g": 51,
    "weights": [
      1,
      2,
      4,
      6,
      7,
      9,
      10,
      12,
      51
    ],
    "terms": 11286,
    "scale": 51840,
    "constraints": [
      49
    ]
  },
  {
    "name": "g51-pattern-77",
    "g": 51,
    "weights": [
      1,
      2,
      5,
      6,
      7,
      8,
      9,
      13,
      51
    ],
    "terms": 11468,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-78",
    "g": 51,
    "weights": [
      1,
      2,
      5,
      6,
      7,
      8,
      10,
      12,
      51
    ],
    "terms": 11194,
    "scale": 51840,
    "constraints": [
      21
    ]
  },
  {
    "name": "g51-pattern-79",
    "g": 51,
    "weights": [
      1,
      2,
      5,
      6,
      7,
      9,
      10,
      11,
      51
    ],
    "terms": 11456,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-80",
    "g": 51,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      7,
      8,
      17,
      51
    ],
    "terms": 11358,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-81",
    "g": 51,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      7,
      9,
      16,
      51
    ],
    "terms": 11375,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-82",
    "g": 51,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      7,
      10,
      15,
      51
    ],
    "terms": 11304,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-83",
    "g": 51,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      7,
      11,
      14,
      51
    ],
    "terms": 11338,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-84",
    "g": 51,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      7,
      12,
      13,
      51
    ],
    "terms": 11354,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-85",
    "g": 51,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      8,
      9,
      15,
      51
    ],
    "terms": 11246,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-86",
    "g": 51,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      8,
      10,
      14,
      51
    ],
    "terms": 11106,
    "scale": 51840,
    "constraints": [
      11
    ]
  },
  {
    "name": "g51-pattern-87",
    "g": 51,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      8,
      11,
      13,
      51
    ],
    "terms": 11374,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-88",
    "g": 51,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      9,
      10,
      13,
      51
    ],
    "terms": 11339,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-89",
    "g": 51,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      9,
      11,
      12,
      51
    ],
    "terms": 11251,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-90",
    "g": 51,
    "weights": [
      1,
      3,
      4,
      5,
      7,
      8,
      9,
      14,
      51
    ],
    "terms": 11393,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-91",
    "g": 51,
    "weights": [
      1,
      3,
      4,
      5,
      7,
      8,
      10,
      13,
      51
    ],
    "terms": 11404,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-92",
    "g": 51,
    "weights": [
      1,
      3,
      4,
      5,
      7,
      8,
      11,
      12,
      51
    ],
    "terms": 11345,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-93",
    "g": 51,
    "weights": [
      1,
      3,
      4,
      5,
      7,
      9,
      10,
      12,
      51
    ],
    "terms": 11312,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-94",
    "g": 51,
    "weights": [
      1,
      3,
      4,
      5,
      8,
      9,
      10,
      11,
      51
    ],
    "terms": 11364,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-95",
    "g": 51,
    "weights": [
      1,
      3,
      4,
      6,
      7,
      8,
      9,
      13,
      51
    ],
    "terms": 11307,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-96",
    "g": 51,
    "weights": [
      1,
      3,
      4,
      6,
      7,
      8,
      10,
      12,
      51
    ],
    "terms": 11041,
    "scale": 51840,
    "constraints": [
      19
    ]
  },
  {
    "name": "g51-pattern-97",
    "g": 51,
    "weights": [
      1,
      3,
      4,
      6,
      7,
      9,
      10,
      11,
      51
    ],
    "terms": 11317,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-98",
    "g": 51,
    "weights": [
      1,
      3,
      5,
      6,
      7,
      8,
      9,
      12,
      51
    ],
    "terms": 11247,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-99",
    "g": 51,
    "weights": [
      1,
      3,
      5,
      6,
      7,
      8,
      10,
      11,
      51
    ],
    "terms": 11442,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-100",
    "g": 51,
    "weights": [
      1,
      4,
      5,
      6,
      7,
      8,
      9,
      11,
      51
    ],
    "terms": 11241,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-101",
    "g": 51,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      7,
      8,
      16,
      51
    ],
    "terms": 10842,
    "scale": 51840,
    "constraints": [
      42
    ]
  },
  {
    "name": "g51-pattern-102",
    "g": 51,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      7,
      9,
      15,
      51
    ],
    "terms": 10966,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-103",
    "g": 51,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      7,
      10,
      14,
      51
    ],
    "terms": 10889,
    "scale": 51840,
    "constraints": [
      42
    ]
  },
  {
    "name": "g51-pattern-104",
    "g": 51,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      7,
      11,
      13,
      51
    ],
    "terms": 11077,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-105",
    "g": 51,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      8,
      9,
      14,
      51
    ],
    "terms": 10883,
    "scale": 51840,
    "constraints": [
      74
    ]
  },
  {
    "name": "g51-pattern-106",
    "g": 51,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      8,
      11,
      12,
      51
    ],
    "terms": 10787,
    "scale": 40320,
    "constraints": [
      75
    ]
  },
  {
    "name": "g51-pattern-107",
    "g": 51,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      9,
      10,
      12,
      51
    ],
    "terms": 10716,
    "scale": 51840,
    "constraints": [
      42
    ]
  },
  {
    "name": "g51-pattern-108",
    "g": 51,
    "weights": [
      2,
      3,
      4,
      5,
      7,
      8,
      9,
      13,
      51
    ],
    "terms": 11059,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-109",
    "g": 51,
    "weights": [
      2,
      3,
      4,
      5,
      7,
      8,
      10,
      12,
      51
    ],
    "terms": 10823,
    "scale": 25344,
    "constraints": [
      7,
      30
    ]
  },
  {
    "name": "g51-pattern-110",
    "g": 51,
    "weights": [
      2,
      3,
      4,
      5,
      7,
      9,
      10,
      11,
      51
    ],
    "terms": 11050,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-pattern-111",
    "g": 51,
    "weights": [
      2,
      3,
      4,
      6,
      7,
      8,
      9,
      12,
      51
    ],
    "terms": 10740,
    "scale": 40320,
    "constraints": [
      83
    ]
  },
  {
    "name": "g51-pattern-112",
    "g": 51,
    "weights": [
      2,
      3,
      5,
      6,
      7,
      8,
      9,
      11,
      51
    ],
    "terms": 10971,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g51-ten-block-1",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      8,
      15,
      51
    ],
    "terms": 23963,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g51-ten-block-2",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      9,
      14,
      51
    ],
    "terms": 23946,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g51-ten-block-3",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      10,
      13,
      51
    ],
    "terms": 24060,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g51-ten-block-4",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      11,
      12,
      51
    ],
    "terms": 23973,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g51-ten-block-5",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      8,
      9,
      13,
      51
    ],
    "terms": 23958,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g51-ten-block-6",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      8,
      10,
      12,
      51
    ],
    "terms": 23641,
    "scale": 423360,
    "constraints": [
      21
    ]
  },
  {
    "name": "g51-ten-block-7",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      9,
      10,
      11,
      51
    ],
    "terms": 23983,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g51-ten-block-8",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      7,
      8,
      9,
      12,
      51
    ],
    "terms": 23999,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g51-ten-block-9",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      7,
      8,
      10,
      11,
      51
    ],
    "terms": 24062,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g51-ten-block-10",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      8,
      9,
      11,
      51
    ],
    "terms": 23988,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g51-ten-block-11",
    "g": 51,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      8,
      9,
      10,
      51
    ],
    "terms": 23972,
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
  if([...strict(51,10)].length) throw Error("unhandled attaching arity");
  const g=51;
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
