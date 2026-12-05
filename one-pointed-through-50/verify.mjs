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
    "name": "g50-pattern-1",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      8,
      19,
      50
    ],
    "terms": 11195,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-2",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      9,
      18,
      50
    ],
    "terms": 10990,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-3",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      10,
      17,
      50
    ],
    "terms": 11128,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-4",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      11,
      16,
      50
    ],
    "terms": 11232,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-5",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      12,
      15,
      50
    ],
    "terms": 11030,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-6",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      13,
      14,
      50
    ],
    "terms": 11150,
    "scale": 51840,
    "constraints": [
      63
    ]
  },
  {
    "name": "g50-pattern-7",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      8,
      9,
      17,
      50
    ],
    "terms": 11140,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-8",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      8,
      11,
      15,
      50
    ],
    "terms": 11088,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-9",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      8,
      12,
      14,
      50
    ],
    "terms": 10897,
    "scale": 51840,
    "constraints": [
      250
    ]
  },
  {
    "name": "g50-pattern-10",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      9,
      10,
      15,
      50
    ],
    "terms": 11009,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-11",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      9,
      11,
      14,
      50
    ],
    "terms": 11167,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-12",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      9,
      12,
      13,
      50
    ],
    "terms": 11075,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-13",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      10,
      11,
      13,
      50
    ],
    "terms": 11143,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-14",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      8,
      9,
      16,
      50
    ],
    "terms": 11092,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-15",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      8,
      10,
      15,
      50
    ],
    "terms": 11130,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-16",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      8,
      11,
      14,
      50
    ],
    "terms": 11167,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-17",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      8,
      12,
      13,
      50
    ],
    "terms": 11122,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-18",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      9,
      10,
      14,
      50
    ],
    "terms": 11110,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-19",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      9,
      11,
      13,
      50
    ],
    "terms": 11298,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-20",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      7,
      10,
      11,
      12,
      50
    ],
    "terms": 11139,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-21",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      8,
      9,
      10,
      13,
      50
    ],
    "terms": 11112,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-22",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      8,
      9,
      11,
      12,
      50
    ],
    "terms": 11109,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-23",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      8,
      18,
      50
    ],
    "terms": 11141,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-24",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      9,
      17,
      50
    ],
    "terms": 11216,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-25",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      10,
      16,
      50
    ],
    "terms": 11135,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-26",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      11,
      15,
      50
    ],
    "terms": 11248,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-27",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      12,
      14,
      50
    ],
    "terms": 11102,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-28",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      8,
      9,
      16,
      50
    ],
    "terms": 11118,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-29",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      8,
      10,
      15,
      50
    ],
    "terms": 11004,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-30",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      8,
      11,
      14,
      50
    ],
    "terms": 11128,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-31",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      8,
      12,
      13,
      50
    ],
    "terms": 11042,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-32",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      9,
      10,
      14,
      50
    ],
    "terms": 11091,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-33",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      9,
      11,
      13,
      50
    ],
    "terms": 11221,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-34",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      5,
      6,
      10,
      11,
      12,
      50
    ],
    "terms": 11054,
    "scale": 51840,
    "constraints": [
      133
    ]
  },
  {
    "name": "g50-pattern-35",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      8,
      9,
      15,
      50
    ],
    "terms": 11181,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-36",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      8,
      10,
      14,
      50
    ],
    "terms": 11112,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-37",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      8,
      11,
      13,
      50
    ],
    "terms": 11300,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-38",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      9,
      10,
      13,
      50
    ],
    "terms": 11181,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-39",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      5,
      7,
      9,
      11,
      12,
      50
    ],
    "terms": 11260,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-40",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      5,
      8,
      9,
      10,
      12,
      50
    ],
    "terms": 11086,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-41",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      6,
      7,
      8,
      9,
      14,
      50
    ],
    "terms": 11083,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-42",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      6,
      7,
      8,
      10,
      13,
      50
    ],
    "terms": 11128,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-43",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      6,
      7,
      8,
      11,
      12,
      50
    ],
    "terms": 11105,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-44",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      6,
      7,
      9,
      10,
      12,
      50
    ],
    "terms": 10993,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-45",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      6,
      8,
      9,
      10,
      11,
      50
    ],
    "terms": 11077,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-46",
    "g": 50,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      8,
      17,
      50
    ],
    "terms": 11181,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-47",
    "g": 50,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      9,
      16,
      50
    ],
    "terms": 11152,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-48",
    "g": 50,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      10,
      15,
      50
    ],
    "terms": 11000,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-49",
    "g": 50,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      11,
      14,
      50
    ],
    "terms": 11176,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-50",
    "g": 50,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      7,
      12,
      13,
      50
    ],
    "terms": 11136,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-51",
    "g": 50,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      8,
      9,
      15,
      50
    ],
    "terms": 11060,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-52",
    "g": 50,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      8,
      11,
      13,
      50
    ],
    "terms": 11179,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-53",
    "g": 50,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      9,
      10,
      13,
      50
    ],
    "terms": 11128,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-54",
    "g": 50,
    "weights": [
      1,
      2,
      4,
      5,
      6,
      9,
      11,
      12,
      50
    ],
    "terms": 11081,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-55",
    "g": 50,
    "weights": [
      1,
      2,
      4,
      5,
      7,
      8,
      9,
      14,
      50
    ],
    "terms": 11172,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-56",
    "g": 50,
    "weights": [
      1,
      2,
      4,
      5,
      7,
      8,
      10,
      13,
      50
    ],
    "terms": 11087,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-57",
    "g": 50,
    "weights": [
      1,
      2,
      4,
      5,
      7,
      8,
      11,
      12,
      50
    ],
    "terms": 11112,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-58",
    "g": 50,
    "weights": [
      1,
      2,
      4,
      5,
      7,
      9,
      10,
      12,
      50
    ],
    "terms": 11130,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-59",
    "g": 50,
    "weights": [
      1,
      2,
      4,
      5,
      8,
      9,
      10,
      11,
      50
    ],
    "terms": 11087,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-60",
    "g": 50,
    "weights": [
      1,
      2,
      4,
      6,
      7,
      8,
      9,
      13,
      50
    ],
    "terms": 11134,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-61",
    "g": 50,
    "weights": [
      1,
      2,
      4,
      6,
      7,
      9,
      10,
      11,
      50
    ],
    "terms": 11121,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-62",
    "g": 50,
    "weights": [
      1,
      2,
      5,
      6,
      7,
      8,
      9,
      12,
      50
    ],
    "terms": 11064,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-63",
    "g": 50,
    "weights": [
      1,
      2,
      5,
      6,
      7,
      8,
      10,
      11,
      50
    ],
    "terms": 11113,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-64",
    "g": 50,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      7,
      8,
      16,
      50
    ],
    "terms": 10973,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-65",
    "g": 50,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      7,
      9,
      15,
      50
    ],
    "terms": 11065,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-66",
    "g": 50,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      7,
      10,
      14,
      50
    ],
    "terms": 11012,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-67",
    "g": 50,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      7,
      11,
      13,
      50
    ],
    "terms": 11210,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-68",
    "g": 50,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      8,
      9,
      14,
      50
    ],
    "terms": 11046,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-69",
    "g": 50,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      8,
      10,
      13,
      50
    ],
    "terms": 11019,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-70",
    "g": 50,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      8,
      11,
      12,
      50
    ],
    "terms": 10960,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-71",
    "g": 50,
    "weights": [
      1,
      3,
      4,
      5,
      6,
      9,
      10,
      12,
      50
    ],
    "terms": 10854,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-72",
    "g": 50,
    "weights": [
      1,
      3,
      4,
      5,
      7,
      8,
      9,
      13,
      50
    ],
    "terms": 11138,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-73",
    "g": 50,
    "weights": [
      1,
      3,
      4,
      5,
      7,
      8,
      10,
      12,
      50
    ],
    "terms": 10992,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-74",
    "g": 50,
    "weights": [
      1,
      3,
      4,
      5,
      7,
      9,
      10,
      11,
      50
    ],
    "terms": 11177,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-75",
    "g": 50,
    "weights": [
      1,
      3,
      4,
      6,
      7,
      8,
      9,
      12,
      50
    ],
    "terms": 10866,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-76",
    "g": 50,
    "weights": [
      1,
      3,
      4,
      6,
      7,
      8,
      10,
      11,
      50
    ],
    "terms": 11041,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-77",
    "g": 50,
    "weights": [
      1,
      3,
      5,
      6,
      7,
      8,
      9,
      11,
      50
    ],
    "terms": 11162,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-78",
    "g": 50,
    "weights": [
      1,
      4,
      5,
      6,
      7,
      8,
      9,
      10,
      50
    ],
    "terms": 10823,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-79",
    "g": 50,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      7,
      8,
      15,
      50
    ],
    "terms": 10663,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-80",
    "g": 50,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      7,
      9,
      14,
      50
    ],
    "terms": 10679,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-81",
    "g": 50,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      7,
      10,
      13,
      50
    ],
    "terms": 10735,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-82",
    "g": 50,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      7,
      11,
      12,
      50
    ],
    "terms": 10753,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-83",
    "g": 50,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      8,
      9,
      13,
      50
    ],
    "terms": 10680,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-84",
    "g": 50,
    "weights": [
      2,
      3,
      4,
      5,
      6,
      9,
      10,
      11,
      50
    ],
    "terms": 10653,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-85",
    "g": 50,
    "weights": [
      2,
      3,
      4,
      5,
      7,
      8,
      9,
      12,
      50
    ],
    "terms": 10641,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-86",
    "g": 50,
    "weights": [
      2,
      3,
      4,
      5,
      7,
      8,
      10,
      11,
      50
    ],
    "terms": 10679,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-87",
    "g": 50,
    "weights": [
      2,
      3,
      4,
      6,
      7,
      8,
      9,
      11,
      50
    ],
    "terms": 10700,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-pattern-88",
    "g": 50,
    "weights": [
      2,
      3,
      5,
      6,
      7,
      8,
      9,
      10,
      50
    ],
    "terms": 10577,
    "scale": 80640,
    "constraints": []
  },
  {
    "name": "g50-ten-block-1",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      8,
      14,
      50
    ],
    "terms": 23371,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g50-ten-block-2",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      9,
      13,
      50
    ],
    "terms": 23530,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g50-ten-block-3",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      10,
      12,
      50
    ],
    "terms": 23294,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g50-ten-block-4",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      8,
      9,
      12,
      50
    ],
    "terms": 23263,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g50-ten-block-5",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      8,
      10,
      11,
      50
    ],
    "terms": 23341,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g50-ten-block-6",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      5,
      7,
      8,
      9,
      11,
      50
    ],
    "terms": 23536,
    "scale": 725760,
    "constraints": []
  },
  {
    "name": "g50-ten-block-7",
    "g": 50,
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      8,
      9,
      10,
      50
    ],
    "terms": 23344,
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
  if([...strict(50,10)].length) throw Error("unhandled attaching arity");
  const g=50;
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
