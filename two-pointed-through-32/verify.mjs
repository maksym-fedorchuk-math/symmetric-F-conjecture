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
 for(let k=8;k<10;k++)if([...sequences(genus,k)].length)throw Error("census arity");
 return records;
}
function replayPointedPair({weights,scale,constraints=[]},certs){
 const genus=weights.reduce((a,b)=>a+b,0), k=weights.length, all=(1<<k)-1, root=k-1, marked=k-2, width=2*genus+1;
 if(k!==9||weights.slice(0,7).some((a,i)=>a<=0||(i>0&&weights[i-1]>=a))||weights[root]>weights[marked])throw Error("invalid pointed list");
 const row=()=>new Int32Array(width);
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
  for(const mask of constraints){let t=0;for(let j=0;j<k;j++)t+=((mask>>order[j])^(mask>>order[(j+1)%k]))&1;if(t>4)return;}
  orderCount++;
  for(let left=0;left<k;left++){
   const i=order[left],a=1<<i;let internal=0;
   for(let right=left+1;right<k;right++){
    const j=order[right],b=1<<j,edge=edges[Math.min(i,j)][Math.max(i,j)];
    addTerm(edge,internal|a,1);addTerm(edge,internal|b,1);
    addTerm(edge,internal,-1);addTerm(edge,internal|a|b,-1);
    internal|=b;
   }
  }
 }
 collect([root],(1<<root)-1);
 if(2*orderCount!==scale)throw Error("scale");
 const fRows=[];
 for(const flag of [0,1]){
  for(let a=flag?0:1;a<=genus;a++){
   for(let b=flag?1:a;b<=genus;b++)for(let c=b;c<=genus;c++){
    if(a+b+c>genus)continue;
    const r=row();const coord=(x,s)=>s?genus+x:x-1;
    for(const [x,s,d] of [[a,flag,1],[b,0,1],[c,0,1],[a+b+c,flag,1],[a+b,flag,-1],[a+c,flag,-1],[b+c,0,-1]])r[coord(x,s)]+=d;
    fRows.push(r);
   }
  }
 }
 const items=new Map(certs);
 if(items.size!==certs.length)throw Error("duplicate cut");
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 let proper=0,singletons=0,terms=0;
 for(let s=1;s<=((1<<root)-1);s++){
  const target=row();
  for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)if(((s>>i)^(s>>j))&1)
   for(let l=0;l<width;l++)target[l]+=edges[i][j][l];
  addTerm(target,s,-scale);
  if(!(s&(s-1))||s===((1<<root)-1)){
   if(items.has(s)||target.some(Boolean))throw Error("singleton equality");singletons++;continue;
  }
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
 if(items.size!==proper)throw Error("extra cut");
 return {weights,rows:fRows.length,proper,singletons,terms,orderCount};
}

const rows = [
  {
    "genus": 28,
    "name": "g28-1",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      0,
      0
    ],
    "scale": 80640,
    "constraints": [],
    "terms": 11903
  },
  {
    "genus": 29,
    "name": "g29-1",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      1,
      0
    ],
    "scale": 80640,
    "constraints": [],
    "terms": 11969
  },
  {
    "genus": 29,
    "name": "g29-2",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      8,
      0,
      0
    ],
    "scale": 51840,
    "constraints": [
      21
    ],
    "terms": 12210
  },
  {
    "genus": 30,
    "name": "g30-1",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      2,
      0
    ],
    "scale": 80640,
    "constraints": [],
    "terms": 12024
  },
  {
    "genus": 30,
    "name": "g30-2",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      1,
      1
    ],
    "scale": 80640,
    "constraints": [],
    "terms": 12037
  },
  {
    "genus": 30,
    "name": "g30-3",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      8,
      1,
      0
    ],
    "scale": 51840,
    "constraints": [
      21
    ],
    "terms": 12214
  },
  {
    "genus": 30,
    "name": "g30-4",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      9,
      0,
      0
    ],
    "scale": 80640,
    "constraints": [],
    "terms": 12697
  },
  {
    "genus": 30,
    "name": "g30-5",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      7,
      8,
      0,
      0
    ],
    "scale": 80640,
    "constraints": [],
    "terms": 12801
  },
  {
    "genus": 31,
    "name": "g31-1",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      3,
      0
    ],
    "scale": 80640,
    "constraints": [],
    "terms": 12119
  },
  {
    "genus": 31,
    "name": "g31-2",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      2,
      1
    ],
    "scale": 80640,
    "constraints": [],
    "terms": 12010
  },
  {
    "genus": 31,
    "name": "g31-3",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      8,
      2,
      0
    ],
    "scale": 51840,
    "constraints": [
      21
    ],
    "terms": 12280
  },
  {
    "genus": 31,
    "name": "g31-4",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      8,
      1,
      1
    ],
    "scale": 51840,
    "constraints": [
      21
    ],
    "terms": 12288
  },
  {
    "genus": 31,
    "name": "g31-5",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      9,
      1,
      0
    ],
    "scale": 80640,
    "constraints": [],
    "terms": 12803
  },
  {
    "genus": 31,
    "name": "g31-6",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      7,
      8,
      1,
      0
    ],
    "scale": 80640,
    "constraints": [],
    "terms": 12911
  },
  {
    "genus": 31,
    "name": "g31-7",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      10,
      0,
      0
    ],
    "scale": 25344,
    "constraints": [
      63,
      87
    ],
    "terms": 13074
  },
  {
    "genus": 31,
    "name": "g31-8",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      7,
      9,
      0,
      0
    ],
    "scale": 80640,
    "constraints": [],
    "terms": 13388
  },
  {
    "genus": 31,
    "name": "g31-9",
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      8,
      0,
      0
    ],
    "scale": 51840,
    "constraints": [
      37
    ],
    "terms": 13083
  },
  {
    "genus": 32,
    "name": "g32-1",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      4,
      0
    ],
    "scale": 80640,
    "constraints": [],
    "terms": 12263
  },
  {
    "genus": 32,
    "name": "g32-2",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      3,
      1
    ],
    "scale": 80640,
    "constraints": [],
    "terms": 12229
  },
  {
    "genus": 32,
    "name": "g32-3",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      7,
      2,
      2
    ],
    "scale": 80640,
    "constraints": [],
    "terms": 12135
  },
  {
    "genus": 32,
    "name": "g32-4",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      8,
      3,
      0
    ],
    "scale": 51840,
    "constraints": [
      21
    ],
    "terms": 12358
  },
  {
    "genus": 32,
    "name": "g32-5",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      8,
      2,
      1
    ],
    "scale": 51840,
    "constraints": [
      21
    ],
    "terms": 12408
  },
  {
    "genus": 32,
    "name": "g32-6",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      9,
      2,
      0
    ],
    "scale": 51840,
    "constraints": [
      7
    ],
    "terms": 12833
  },
  {
    "genus": 32,
    "name": "g32-7",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      9,
      1,
      1
    ],
    "scale": 80640,
    "constraints": [],
    "terms": 12796
  },
  {
    "genus": 32,
    "name": "g32-8",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      7,
      8,
      2,
      0
    ],
    "scale": 51840,
    "constraints": [
      7
    ],
    "terms": 13016
  },
  {
    "genus": 32,
    "name": "g32-9",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      7,
      8,
      1,
      1
    ],
    "scale": 51840,
    "constraints": [
      7
    ],
    "terms": 12938
  },
  {
    "genus": 32,
    "name": "g32-10",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      10,
      1,
      0
    ],
    "scale": 25344,
    "constraints": [
      63,
      87
    ],
    "terms": 13125
  },
  {
    "genus": 32,
    "name": "g32-11",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      7,
      9,
      1,
      0
    ],
    "scale": 80640,
    "constraints": [],
    "terms": 13494
  },
  {
    "genus": 32,
    "name": "g32-12",
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      8,
      1,
      0
    ],
    "scale": 51840,
    "constraints": [
      37
    ],
    "terms": 13206
  },
  {
    "genus": 32,
    "name": "g32-13",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      6,
      11,
      0,
      0
    ],
    "scale": 51840,
    "constraints": [
      63
    ],
    "terms": 13764
  },
  {
    "genus": 32,
    "name": "g32-14",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      7,
      10,
      0,
      0
    ],
    "scale": 40320,
    "constraints": [
      61
    ],
    "terms": 13764
  },
  {
    "genus": 32,
    "name": "g32-15",
    "weights": [
      1,
      2,
      3,
      4,
      5,
      8,
      9,
      0,
      0
    ],
    "scale": 80640,
    "constraints": [],
    "terms": 13678
  },
  {
    "genus": 32,
    "name": "g32-16",
    "weights": [
      1,
      2,
      3,
      4,
      6,
      7,
      9,
      0,
      0
    ],
    "scale": 80640,
    "constraints": [],
    "terms": 13603
  },
  {
    "genus": 32,
    "name": "g32-17",
    "weights": [
      1,
      2,
      3,
      5,
      6,
      7,
      8,
      0,
      0
    ],
    "scale": 80640,
    "constraints": [],
    "terms": 13775
  }
];
for(let genus=28;genus<=32;genus++){
 const pending=new Set(census(genus).map(w=>w.join()));
 for(const c of rows.filter(x=>x.genus===genus)){
  if(!pending.delete(c.weights.join()))throw Error("unexpected census entry");
  const cert=decode(readFileSync(new URL("certificates/"+c.name+".txt",import.meta.url),"utf8").trim());
  const r=replayPointedPair(c,cert);
  if(r.terms!==c.terms||r.proper!==246||r.singletons!==9)throw Error("unexpected verification counts");
  console.log(JSON.stringify({genus,name:c.name,...r}));
 }
 if(pending.size)throw Error("missing census entry");
}
