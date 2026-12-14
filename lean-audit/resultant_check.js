// Independent resultant/Pellet/Wronskian sign replay over prime fields.
// Run with node lean-audit/resultant_check.js. No dependencies.
function mod(x,p) { return ((x%p)+p)%p; }
function inv(x,p) {
  for(let y=1;y<p;y++) if(mod(x*y,p)===1) return y;
  throw Error("zero inverse");
}
function trim(a,p) { a=a.map(x=>mod(x,p)); while(a.length && !a.at(-1)) a.pop(); return a; }
function add(a,b,p) { return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+(b[i]||0)),p); }
function neg(a,p) { return trim(a.map(x=>-x),p); }
function mul(a,b,p) {
  if(!a.length||!b.length) return [];
  let c=Array(a.length+b.length-1).fill(0);
  for(let i=0;i<a.length;i++) for(let j=0;j<b.length;j++) c[i+j]+=a[i]*b[j];
  return trim(c,p);
}
function deriv(a,p) { return trim(a.slice(1).map((x,i)=>x*(i+1)),p); }
function rem(a,b,p) {
  a=a.slice();
  while(a.length>=b.length) {
    let t=Array(a.length-b.length).fill(0).concat([mod(a.at(-1)*inv(b.at(-1),p),p)]);
    a=add(a,neg(mul(t,b,p),p),p);
  }
  return a;
}
function quotient(a,b,p) {
  let q=[];
  while(a.length>=b.length) {
    let t=Array(a.length-b.length).fill(0).concat([mod(a.at(-1)*inv(b.at(-1),p),p)]);
    q=add(q,t,p); a=add(a,neg(mul(t,b,p),p),p);
  }
  if(a.length) throw Error("nonexact division");
  return q;
}
function det(a,p) {
  let d=1;
  for(let i=0;i<a.length;i++) {
    let j=i; while(j<a.length && !a[j][i]) j++;
    if(j===a.length) return 0;
    if(i!==j){ [a[i],a[j]]=[a[j],a[i]]; d=-d; }
    let u=a[i][i]; d=mod(d*u,p);
    for(j=i+1;j<a.length;j++) {
      let t=mod(a[j][i]*inv(u,p),p);
      for(let k=i;k<a.length;k++) a[j][k]=mod(a[j][k]-t*a[i][k],p);
    }
  }
  return mod(d,p);
}
// Sylvester determinant, conventional Res(f,g)=lc(f)^deg(g) prod_{f(alpha)=0} g(alpha).
function res(f,g,p) {
  if(!f.length) throw Error("zero first polynomial excluded");
  if(!g.length) return f.length===1 ? 1 : 0;
  let n=f.length-1,m=g.length-1, a=[];
  for(let i=0;i<m;i++) a.push(Array.from({length:n+m},(_,j)=>f[n-j+i]||0));
  for(let i=0;i<n;i++) a.push(Array.from({length:n+m},(_,j)=>g[m-j+i]||0));
  return det(a,p);
}
function* monics(d,p) {
  for(let v=0;v<p**d;v++){
    let a=[],x=v;
    for(let i=0;i<d;i++){a.push(x%p);x=Math.floor(x/p);}
    yield a.concat([1]);
  }
}
function factors(f,p) {
  let a=f.slice(),out=[];
  for(let d=1;2*d<=a.length-1;d++) for(let g of monics(d,p)) {
    let e=0;
    while(a.length>=g.length && !rem(a,g,p).length) {a=quotient(a,g,p);e++;}
    if(e) out.push([g,e]);
  }
  if(a.length>1) out.push([a,1]);
  return out;
}
function chi(x,p) {
  x=mod(x,p); if(!x) return 0;
  for(let i=1;i<p;i++) if(mod(i*i,p)===x) return 1;
  return -1;
}
function sgn(n){return n%2 ? -1:1;}
function requireEqual(a,b,tag){if(a!==b) throw Error(tag+": "+a+" != "+b);}
function run() {
  let rows=[];
  for(const [p,maxN] of [[3,4],[5,3],[7,2]]) {
    let pell=0,regular=0,zero=0,constant=0,degreeDrop=0;
    for(let n=1;n<=maxN;n++) for(let f of monics(n,p)){
      let fs=factors(f,p),mu=fs.some(([,e])=>e>1)?0:sgn(fs.length);
      requireEqual(mu,sgn(n)*chi(sgn(n*(n-1)/2)*res(f,deriv(f,p),p),p),"Pellet");
      pell++;
      for(let m=0;m<=2;m++) for(let Q of monics(m,p)){
        let u=rem(f,Q,p);
        let ru=res(Q,u,p);
        if(!ru) continue;
        let D=add(mul(Q,deriv(f,p),p),neg(mul(deriv(Q,p),f,p),p),p);
        if(!D.length){requireEqual(mu,0,"zero Wronskian");zero++;continue;}
        if(D.length===1) constant++;
        if(deriv(f,p).length<n) degreeDrop++;
        let denom=mod(sgn(n*m)*ru,p);
        requireEqual(res(f,Q,p),denom,"denominator");
        let scalar=mod(sgn(n*(D.length-1))*inv(denom,p),p);
        requireEqual(res(f,deriv(f,p),p),mod(scalar*res(D,f,p),p),"Wronskian resultant");
        requireEqual(mu,sgn(n)*chi(sgn(n*(n-1)/2)*scalar,p)*chi(res(D,f,p),p),"family character");
        regular++;
      }
    }
    rows.push({p,pell,regular,zero,constant,degreeDrop});
  }
  // A nonmonic first polynomial cannot use the monic reduction rule:
  // Res(2X+1,X)=-1, Res(2X+1,-1/2)=-1/2 over F_5.
  requireEqual(res([1,2],[0,1],5),4,"nonmonic resultant");
  requireEqual(res([1,2],[2],5),2,"nonmonic remainder resultant");
  return rows;
}
if(typeof process!=="undefined" && typeof console!=="undefined") console.log(JSON.stringify(run()));

// Independent replay of the degree-half second Mangoldt expansion and affine pair bijection.
function longReplay() {
  const rows=[];
  function coprime(a,b,p) {
    while(b.length) [a,b]=[b,rem(a,b,p)];
    return a.length===1;
  }
  for(const [p,maxN,affineN] of [[3,5,4],[5,4,3]]) {
    const cache=Array.from({length:maxN+1},(_,d)=>[...monics(d,p)]);
    const muMemo=new Map();
    function mu(f) {
      const key=f.join(",");
      if(!muMemo.has(key)){
        const fs=factors(f,p);
        muMemo.set(key,fs.some(([,e])=>e>1)?0:(fs.length%2?-1:1));
      }
      return muMemo.get(key);
    }
    let second=0,blocks=0,pairs=0,constantQ=0,tie=0,upper=0;
    for(let n=1;n<=maxN;n++) for(const N of cache[n]){
      let lambda=0;
      const fs=factors(N,p);
      if(fs.length===1) lambda=fs[0][0].length-1;
      let lower=0,high=0;
      for(let l=0;l<=n;l++){
        let direct=0,split=0;
        for(const L of cache[l]) if(!rem(N,L,p).length) direct+=l*mu(L);
        const k=Math.min(l,n-l);
        for(const Q of cache[k]) if(!rem(N,Q,p).length){
          const Z=quotient(N,Q,p);
          requireEqual(Z.length-1,n-k,"complement degree");
          split+=l*mu(l<=Math.floor(n/2)?Q:Z);
        }
        requireEqual(split,direct,"second divisor term");
        if(l<=Math.floor(n/2)) lower+=split; else high+=split;
        second++;
      }
      requireEqual(-(lower+high),lambda,"second Mangoldt expansion");
    }
    for(let n=1;n<=affineN;n++){
      const shifts=[[1],[2],...(n>=2?[[0,1],[1,1]]:[]),...(n>=3?[[1,0,1]]:[])];
      for(const h of shifts) for(let j=Math.floor(101*n/200)+1;j<=n;j++){
        for(let k=0;k<=Math.floor(n/2);k++){
          const d=j-k;
          if(!(k<j && n<200*d && d<=n)) throw Error("W degree");
          let eligible=0;
          for(const B of cache[n-j]) for(const Q of cache[k]){
            if(!coprime(B,h,p)||!coprime(Q,h,p)||!coprime(B,Q,p))continue;
            eligible++;blocks++;
            if(k===0)constantQ++;
            if(2*k===n)tie++;else upper++;
            const us=cache[k].map(f=>trim(f.slice(0,-1),p)).filter(u=>!rem(add(h,mul(B,u,p),p),Q,p).length);
            requireEqual(us.length,1,"unique residue u");
            const u=us[0],v=quotient(add(h,mul(B,u,p),p),Q,p);
            const direct=[],affine=[];
            for(const C of cache[j]){
              if(!coprime(C,h,p))continue;
              const N=add(h,mul(B,C,p),p);
              if(rem(N,Q,p).length)continue;
              const Z=quotient(N,Q,p);
              direct.push([C.join(","),Z.join(","),mu(C),mu(C)*mu(Z)].join("|"));
            }
            for(const W of cache[d]){
              const C=add(u,mul(Q,W,p),p),Z=add(v,mul(B,W,p),p);
              requireEqual(C.length-1,j,"C degree");
              requireEqual(Z.length-1,n-k,"Z degree");
              requireEqual(add(h,mul(B,C,p),p).join(","),mul(Q,Z,p).join(","),"affine equation");
              if(coprime(C,h,p))affine.push([C.join(","),Z.join(","),mu(C),mu(C)*mu(Z)].join("|"));
            }
            requireEqual(JSON.stringify(affine.sort()),JSON.stringify(direct.sort()),"weighted pair bijection");
            pairs+=direct.length;
          }
          if(eligible>p**(n-d))throw Error("pair bound");
        }
      }
    }
    rows.push({p,second,blocks,pairs,constantQ,tie,upper});
  }
  return rows;
}
if(typeof process!=="undefined" && typeof console!=="undefined") console.log(JSON.stringify({longReplay:longReplay()}));

// Replay the entire outer degree term and derivative partition.
function outerFiberReplay() {
  const rows=[];
  function cp(a,b,p) { while(b.length) [a,b]=[b,rem(a,b,p)]; return a.length===1; }
  for(const [p,maxN] of [[3,4],[5,3]]) {
    const cache=Array.from({length:maxN+1},(_,d)=>[...monics(d,p)]);
    const mu=f=>{const fs=factors(f,p);return fs.some(([,e])=>e>1)?0:sgn(fs.length);};
    const lambda=f=>{const fs=factors(f,p);return fs.length===1?fs[0][0].length-1:0;};
    let terms=0,blocks=0,fibers=0,zero=0,midpoint=0,longParts=0,pairCaps=0,weightCaps=0,packetChecks=0,emptyBlocks=0;
    for(let n=1;n<=maxN;n++) for(const h of [[1],[2],...(n>1?[[0,1],[1,1]]:[])]) {
      let originalLong=0,assembledLong=0,indexCount=0; const blockRecords=[];
      for(let j=Math.floor(101*n/200)+1;j<=n;j++) {
        let original=0,total=0;
        for(const C of cache[j]) if(cp(C,h,p)) for(const B of cache[n-j]) if(cp(B,h,p))
          original-=j*mu(C)*lambda(add(h,mul(B,C,p),p));
        for(let l=0;l<=n;l++) {
          const k=Math.min(l,n-l),d=j-k,t=Math.ceil(d/p);
          let direct=0,reordered=0,eligible=0; const packetRecords=[];
          indexCount++;
          if(!(k<=Math.floor(n/2) && d>0 && n<200*d && d<=n && j*l<=n*n))throw Error("degree block budget");
          for(const C of cache[j]) if(cp(C,h,p)) for(const B of cache[n-j]) if(cp(B,h,p)) {
            const N=add(h,mul(B,C,p),p);
            for(const L of cache[l]) if(!rem(N,L,p).length) direct+=mu(C)*mu(L);
          }
          for(const B of cache[n-j]) if(cp(B,h,p)) for(const Q of cache[k]) if(cp(Q,h,p)&&cp(B,Q,p)) {
            eligible++;
            const u=cache[k].map(f=>trim(f.slice(0,-1),p)).find(a=>!rem(add(h,mul(B,a,p),p),Q,p).length);
            if(u===undefined)throw Error("missing u");
            const v=quotient(add(h,mul(B,u,p),p),Q,p);
            const bins=new Map();
            let wsum=0;
            for(const W of cache[d]) {
              const C=add(u,mul(Q,W,p),p),Z=add(v,mul(B,W,p),p);
              const w=cp(C,h,p)?mu(C)*mu(l<=Math.floor(n/2)?Q:Z):0;
              if(Math.abs(w)>1)throw Error("affine weight budget");
              weightCaps++;
              const key=deriv(W,p).join(",");
              const bin=bins.get(key)||{count:0,sum:0};
              bin.count++;bin.sum+=w;bins.set(key,bin);wsum+=w;
            }
            requireEqual(bins.size,p**(d-t),"outer derivative count");
            let normalized=0;
            for(const bin of bins.values()) {
              requireEqual(bin.count,p**t,"outer fiber cardinality");
              normalized+=bin.sum;
              if(!bin.sum)zero++;
              fibers++;
            }
            requireEqual(normalized,wsum,"outer weighted fiber partition");
            const nums=[...bins.values()].reverse().map(bin=>BigInt(bin.sum));
            // Common denominator p^t is exact; cancel only after summation.
            const den=BigInt(p)**BigInt(t);
            const scaled=den*nums.reduce((a,b)=>a+b,0n);
            requireEqual(scaled/den,BigInt(wsum),"indexed packet value");
            packetRecords.push(scaled/den);packetChecks++;
            reordered+=normalized;blocks++;
            if(2*l===n)midpoint++;
          }
          if(eligible>p**(n-d))throw Error("degree block pair budget");
          requireEqual(packetRecords.length,eligible,"indexed packet count");
          if(!eligible)emptyBlocks++;
          const blockValue=BigInt(j*l)*packetRecords.reverse().reduce((a,b)=>a+b,0n);
          requireEqual(blockValue,BigInt(j*l*direct),"indexed block value");
          blockRecords.push(blockValue);
          pairCaps++;
          requireEqual(reordered,direct,"outer factor exchange");
          total+=j*l*reordered;terms++;
        }
        requireEqual(total,original,"full long divisor degree");
        originalLong+=original;assembledLong+=total;
      }
      if(indexCount>2*n*n)throw Error("outer index budget");
      requireEqual(assembledLong,originalLong,"full longPart");
      requireEqual(blockRecords.length,indexCount,"indexed block count");
      requireEqual(blockRecords.reverse().reduce((a,b)=>a+b,0n),BigInt(originalLong),"indexed longPart");
      longParts++;
    }
    rows.push({p,terms,blocks,fibers,zero,midpoint,longParts,pairCaps,weightCaps,packetChecks,emptyBlocks});
  }
  return rows;
}
if(typeof process!=="undefined" && typeof console!=="undefined") console.log(JSON.stringify({outerFiberReplay:outerFiberReplay()}));

 // Direct Goldbach counts and proper-power discrepancy, including h=0.
function goldbachReplay() {
  const rows=[];
  for(const [p,maxN] of [[3,4],[5,3],[7,2]]) {
    let targets=0,pairs=0,exceptional=0,nonTwin=0,maxError=0,witness=null;
    for(let n=1;n<=maxN;n++) {
      const fs=[...monics(n,p)];
      const data=new Map(fs.map(f=>{const fac=factors(f,p);return [f.join(","),{prime:fac.length===1&&fac[0][1]===1,lambda:fac.length===1?fac[0][0].length-1:0}];}));
      for(const monic of fs) {
        const h=trim(monic.slice(0,-1),p),target=h.concat(Array(n-h.length).fill(0),[2]);
        let count=0,weighted=0,exc=0,twin=0;
        for(const f of fs) {
          const g=add(target,neg(f,p),p),x=data.get(f.join(",")),y=data.get(g.join(","));
          if(!y)throw Error("Goldbach partner not monic");
          requireEqual(add(target,neg(g,p),p).join(","),f.join(","),"Goldbach involution");
          count+=Number(x.prime&&y.prime); weighted+=x.lambda*y.lambda;
          exc+=Number((x.lambda&&!x.prime)||(y.lambda&&!y.prime))?1:0;
          const t=data.get(add(f,h,p).join(","));
          twin+=Number(x.prime&&t.prime);pairs++;
        }
        const err=weighted-n*n*count;
        if(err<0||err>n*n*exc||exc>2*(n+1)**2*p**Math.floor(n/2)||err>8*n**4*p**Math.floor(n/2))throw Error("Goldbach proper-power bound");
        maxError=Math.max(maxError,err);exceptional+=exc;targets++;
        if(count!==twin){nonTwin++;if(!witness&&h.length)witness={n,h,count,twin};}
      }
    }
    rows.push({p,targets,pairs,exceptional,maxError,nonTwin,witness});
  }
  return rows;
}
if(typeof process!=="undefined" && typeof console!=="undefined") console.log(JSON.stringify({goldbachReplay:goldbachReplay()}));

// Exact finite Euler coefficients, Goldbach reflection, and representative regression.
function tailBoundaryReplay() {
  function gcd(a,b) { a=a<0n?-a:a; b=b<0n?-b:b; while(b){[a,b]=[b,a%b];} return a; }
  function rat(a,b=1n) { if(!b)throw Error("rational zero denominator"); if(b<0n){a=-a;b=-b;} const g=gcd(a,b);return [a/g,b/g]; }
  function plus([a,b],[c,d]) {return rat(a*d+b*c,b*d);}
  function times([a,b],[c,d]) {return rat(a*c,b*d);}
  function same(a,b,tag){requireEqual(a.join("/"),b.join("/"),tag);}
  function cp(a,b,p) {while(b.length)[a,b]=[b,rem(a,b,p)];return a.length===1;}
  const rows=[];
  for(const [p,N,G] of [[3,5,4],[5,4,3],[7,3,2]]) {
    const cache=Array.from({length:N+1},(_,d)=>[...monics(d,p)]);
    const data=new Map();
    for(const f of cache.flat()) {
      const fs=factors(f,p),sq=fs.every(([,e])=>e===1);
      let phi=1n;
      for(const [P,e] of fs){const q=BigInt(p)**BigInt(P.length-1);phi*=q**BigInt(e-1)*(q-1n);}
      data.set(f.join(","),{fs,mu:sq?sgn(fs.length):0,phi,lambda:fs.length===1?fs[0][0].length-1:0,prime:fs.length===1&&fs[0][1]===1});
    }
    const primes=cache.flat().filter(f=>data.get(f.join(",")).prime);
    let eulerCoeffs=0,cumulative=0,totients=0,targets=0,pairs=0,powerError=0;
    for(const h of [[1],[0,1],[1,1],[0,0,1],[1,0,1]]) {
      const a=Array.from({length:N+1},()=>rat(0n));a[0]=rat(1n);
      for(const P of primes) if(cp(P,h,p)) {
        const d=P.length-1,w=rat(-1n,BigInt(p)**BigInt(d)-1n);
        for(let k=N;k>=d;k--)a[k]=plus(a[k],times(w,a[k-d]));
      }
      let cumulativeA=rat(0n);
      for(let j=0;j<=N;j++){
        let direct=rat(0n),H=rat(0n);
        for(const f of cache[j]){
          const {fs,mu,phi}=data.get(f.join(","));
          if(cp(f,h,p)) direct=plus(direct,rat(BigInt(mu),phi));
          let w=rat(1n);
          for(const [P] of fs) if(cp(P,h,p))w=times(w,rat(-1n,BigInt(p)**BigInt(P.length-1)-1n));
          H=plus(H,w);
        }
        same(a[j],direct,"finite Euler coefficient");eulerCoeffs++;
        cumulativeA=plus(cumulativeA,direct);
        same(times(cumulativeA,rat(BigInt(p)**BigInt(j))),H,"cumulative Euler weight");cumulative++;
      }
    }
    for(let d=0;d<=Math.min(3,N);d++)for(const f of cache[d]){
      const {phi}=data.get(f.join(","));
      const count=cache[d].filter(a=>cp(trim(a.slice(0,-1),p),f,p)).length;
      requireEqual(BigInt(count),phi,"totient by enumeration");totients++;
    }
    for(let n=1;n<=G;n++)for(const lower of cache[n]){
      const target=lower.slice();target[n]=2;
      let corr=0,count=0,exceptions=0;
      for(const f of cache[n]){
        const g=add(target,neg(f,p),p);
        requireEqual(g.length,n+1,"Goldbach degree");
        requireEqual(g[n],1,"Goldbach monic");
        requireEqual(add(target,neg(g,p),p).join(","),f.join(","),"Goldbach involution");
        const a=data.get(f.join(",")),b=data.get(g.join(","));
        corr+=a.lambda*b.lambda;
        if(a.prime&&b.prime)count++;
        if((a.lambda&&!a.prime)||(b.lambda&&!b.prime))exceptions++;
        pairs++;
      }
      if(Math.abs(corr-n*n*count)>n*n*exceptions || Math.abs(corr-n*n*count)>8*n**4*p**Math.floor(n/2))throw Error("Goldbach proper-power error");
      if(corr!==n*n*count)powerError++;
      targets++;
    }
    rows.push({p,eulerCoeffs,cumulative,totients,targets,pairs,powerError});
  }
  // F3, W0=T^2+1, r=W0'=2T, P=T. The local character at s=0
  // depends on W0 mod P, not r mod P. Complete sums may agree by translation.
  const W0=[1,0,1],r=deriv(W0,3);
  requireEqual(chi(rem(W0,[0,1],3)[0]||0,3),1,"representative character");
  requireEqual(chi(rem(r,[0,1],3)[0]||0,3),0,"derivative character");
  return {rows,representativeRegression:1};
}
if(typeof process!=="undefined" && typeof console!=="undefined") console.log(JSON.stringify({tailBoundaryReplay:tailBoundaryReplay()}));

 // Noncoprime Goldbach terms: exactly the possible diagonal, not the twin deletion.
function goldbachDiagonalReplay() {
  const rows=[];
  for(const [p,maxN] of [[3,4],[5,3],[7,2]]) {
    let targets=0,pairs=0,nonzero=0,maxLoss=0,witness=null;
    const cp=(a,b)=>{while(b.length)[a,b]=[b,rem(a,b,p)];return a.length===1;};
    for(let n=1;n<=maxN;n++) {
      const fs=[...monics(n,p)];
      const data=new Map(fs.map(f=>{const fac=factors(f,p);return [f.join(","),fac.length===1?fac[0][0].length-1:0];}));
      for(const lower of fs) {
        const target=lower.slice();target[n]=2;
        let loss=0,diagonal=0,deleted=0;
        for(const f of fs){
          const g=add(target,neg(f,p),p);
          const w=data.get(f.join(","))*data.get(g.join(","));
          const eq=f.join(",")===g.join(",");
          if(eq)diagonal++;
          if(!cp(f,target)&&w){if(!eq)throw Error("noncoprime off diagonal");loss+=w;deleted++;}
          pairs++;
        }
        if(diagonal!==1||deleted>1||loss>n*n)throw Error("Goldbach diagonal budget");
        if(loss){nonzero++;if(!witness)witness={n,target,loss};}
        maxLoss=Math.max(maxLoss,loss);targets++;
      }
    }
    rows.push({p,targets,pairs,nonzero,maxLoss,witness});
  }
  return rows;
}
if(typeof process!=="undefined" && typeof console!=="undefined") console.log(JSON.stringify({goldbachDiagonalReplay:goldbachDiagonalReplay()}));

 // Independent replay of Goldbach divisor expansion and short progression.
function goldbachDivisorReplay() {
  const rows=[];
  for(const [p,maxN] of [[3,4],[5,3],[7,2]]) {
    let targets=0,divisorTerms=0,progressions=0,constantModuli=0,dropChecks=0,positiveDrops=0,maxDrop=0;
    const cache=Array.from({length:maxN+1},(_,d)=>[...monics(d,p)]);
    const cp=(a,b)=>{while(b.length)[a,b]=[b,rem(a,b,p)];return a.length===1;};
    const mu=f=>{const a=factors(f,p);return a.every(([,e])=>e===1)?sgn(a.length):0;};
    const lam=f=>{const a=factors(f,p);return a.length===1?a[0][0].length-1:0;};
    for(let n=1;n<=maxN;n++) for(const a of cache[n]) {
      const T=a.slice(); T[n]=2;
      let direct=0,expanded=0;
      for(const f of cache[n])if(cp(f,T)) direct+=lam(f)*lam(add(T,neg(f,p),p));
      for(let j=0;j<=n;j++){
        let term=0;
        for(const C of cache[j]){
          let s=0,prog=0,kept=0;
          for(const B of cache[n-j]){
            const G=add(T,neg(mul(C,B,p),p),p);
            if(G.length!==n+1||G[n]!==1)throw Error("reflected progression not monic");
            s+=lam(G);
            if(cp(B,T)) kept+=lam(G);
            else if(cp(G,T)) throw Error('omitted partner unexpectedly coprime');
            if(cp(C,T)&&cp(B,T))term-=j*mu(C)*lam(G);
          }
          for(const G of cache[n])if(!rem(add(G,neg(T,p),p),C,p).length)prog+=lam(G);
          requireEqual(s,prog,"Goldbach reflected progression");
          if(prog-kept<0||prog-kept>n)throw Error("Goldbach omitted weight bound");
          dropChecks++;if(prog>kept)positiveDrops++;maxDrop=Math.max(maxDrop,prog-kept);
          progressions++;
          if(j===0)constantModuli++;
        }
        expanded+=term;divisorTerms++;
      }
      requireEqual(direct,expanded,"Goldbach coprime divisor expansion");
      targets++;
    }
    rows.push({p,targets,divisorTerms,progressions,constantModuli,dropChecks,positiveDrops,maxDrop});
  }
  return rows;
}
if(typeof process!=="undefined" && typeof console!=="undefined") console.log(JSON.stringify({goldbachDivisorReplay:goldbachDivisorReplay()}));

// Signed exponent boxes, local geometric sums and Abel telescoping.
function eulerBoxReplay() {
  function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
  function rat(a,b=1n){if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b;}let g=gcd(a,b);return [a/g,b/g];}
  function plus([a,b],[c,d]){return rat(a*d+b*c,b*d);}
  function times([a,b],[c,d]){return rat(a*c,b*d);}
  function minus(a,b){return plus(a,[-b[0],b[1]]);}
  function abs([a,b]){return [a<0n?-a:a,b];}
  function le([a,b],[c,d]){return a*d<=b*c;}
  function eq(a,b,tag){requireEqual(a.join("/"),b.join("/"),tag);}
  const rows=[];
  for(const p of [3,5,7,11]){
    const ps=[...monics(1,p)].slice(0,3);
    ps.push(...[...monics(2,p)].filter(f=>factors(f,p).length===1&&factors(f,p)[0][1]===1).slice(0,2));
    let boxes=0,points=0,localBounds=0,abel=0;
    for(const h of [[1],ps[0],mul(ps[0],ps[1],p),mul(ps[0],ps[3],p)]) {
      for(let N=0;N<=3;N++){
        let signed=rat(1n),absolute=rat(1n),major=rat(1n);
        const local=(P,e,t)=>{
          if(!e)return rat(1n);
          let d=P.length-1,Q=BigInt(p)**BigInt(d);
          let b=rem(h,P,p).length?rat(-1n,Q-1n):rat(1n);
          return times(b,rat(t[0]**BigInt(e*d),t[1]**BigInt(e*d)));
        };
        for(const P of ps){
          let sum=rat(0n),as=rat(0n);
          for(let e=0;e<=N;e++){
            sum=plus(sum,local(P,e,rat(1n,BigInt(p))));
            as=plus(as,abs(local(P,e,rat(1n,2n))));
          }
          signed=times(signed,sum);absolute=times(absolute,as);
          const d=P.length-1,Q=BigInt(p)**BigInt(d);
          const b=rem(h,P,p).length?plus(rat(1n),rat(4n,(2n*BigInt(p))**BigInt(d))):rat(2n);
          if(!le(as,b))throw Error("local Euler majorant");
          major=times(major,b);localBounds++;
          let localExact=plus(rat(1n),times(rem(h,P,p).length?rat(-1n,Q-1n):rat(1n),rat(1n,Q-1n)));
          let singular=rem(h,P,p).length?minus(rat(1n),rat(1n,(Q-1n)**2n)):rat(Q,Q-1n);
          eq(localExact,singular,"local singular factor");
        }
        const seen=new Set();let actual=rat(0n),actualAbs=rat(0n);
        function visit(i,f){
          if(i===ps.length){
            let key=f.join(",");
            if(seen.has(key))throw Error("box not injective");seen.add(key);
            let a=rat(1n);
            for(const [P] of factors(f,p))if(rem(h,P,p).length)
              a=times(a,rat(-1n,BigInt(p)**BigInt(P.length-1)-1n));
            const d=f.length-1;
            actual=plus(actual,times(a,rat(1n,BigInt(p)**BigInt(d))));
            actualAbs=plus(actualAbs,abs(times(a,rat(1n,2n**BigInt(d)))));
            return;
          }
          let g=f;
          for(let e=0;e<=N;e++){visit(i+1,g);g=mul(g,ps[i],p);}
        }
        visit(0,[1]);
        eq(actual,signed,"signed Euler box");
        eq(actualAbs,absolute,"absolute Euler box");
        if(!le(actualAbs,major))throw Error("box majorant");
        boxes++;points+=seen.size;
      }
      const a=Array.from({length:7},()=>rat(0n));a[0]=rat(1n);
      for(const P of ps)if(rem(h,P,p).length){
        const d=P.length-1,w=rat(-1n,BigInt(p)**BigInt(d)-1n);
        for(let j=6;j>=d;j--)a[j]=plus(a[j],times(w,a[j-d]));
      }
      let H=rat(0n),sumH=rat(0n),weighted=rat(0n);
      for(let j=0;j<=6;j++){
        H=plus(H,a[j]);weighted=plus(weighted,times(rat(BigInt(j)),a[j]));
        eq(weighted,minus(times(rat(BigInt(j)),H),sumH),"Abel telescoping");
        sumH=plus(sumH,H);abel++;
      }
    }
    rows.push({p,boxes,points,localBounds,abel});
  }
  return rows;
}
if(typeof process!=="undefined" && typeof console!=="undefined") console.log(JSON.stringify({eulerBoxReplay:eulerBoxReplay()}));
