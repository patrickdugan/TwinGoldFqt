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

// Exhaust all full targets T=2X^n+h, including h=0, in the small degree boxes.
function goldbachLongReplay() {
  function cp(a,b,p) { while(b.length) [a,b]=[b,rem(a,b,p)]; return a.length===1; }
  const rows=[];
  for(const [p,maxN] of [[3,4],[5,3],[7,2]]) {
    const cache=Array.from({length:maxN+1},(_,d)=>[...monics(d,p)]);
    const mu=f=>{const fs=factors(f,p);return fs.some(([,e])=>e>1)?0:sgn(fs.length);};
    const lambda=f=>{const fs=factors(f,p);return fs.length===1?fs[0][0].length-1:0;};
    let targets=0,degreeTerms=0,blocks=0,fibers=0,weights=0,upper=0,zeroRemainders=0,split=0;
    for(let n=1;n<=maxN;n++) for(const F of cache[n]) {
      const T=F.slice(); T[n]=2; targets++;
      if(T.slice(0,n).every(x=>x===0))zeroRemainders++;
      let directLong=0,reindexLong=0,coprimeCorr=0,short=0,full=0;
      for(const f of cache[n]){
        const g=add(T,neg(f,p),p);
        const w=lambda(f)*lambda(g); full+=w; if(cp(f,T,p))coprimeCorr+=w;
      }
      if(full-coprimeCorr<0||full-coprimeCorr>n*n)throw Error("diagonal correction");
      for(let j=0;j<=n;j++){
        let D=0;
        for(const C of cache[j]) if(cp(C,T,p)) for(const B of cache[n-j]) if(cp(B,T,p))
          D-=j*mu(C)*lambda(add(T,neg(mul(B,C,p),p),p));
        if(j<=Math.floor(101*n/200)){short+=D;continue;}
        directLong+=D;let R=0;degreeTerms++;
        for(let l=0;l<=n;l++){
          const k=Math.min(l,n-l),d=j-k,t=Math.ceil(d/p);let directBlock=0,affineBlock=0;
          for(const C of cache[j]) if(cp(C,T,p)) for(const B of cache[n-j]) if(cp(B,T,p)){
            const N=add(T,neg(mul(B,C,p),p),p);
            for(const L of cache[l])if(!rem(N,L,p).length)directBlock+=mu(C)*mu(L);
          }
          for(const B of cache[n-j])if(cp(B,T,p))for(const Q of cache[k])if(cp(Q,T,p)&&cp(B,Q,p)){
            const us=cache[k].map(f=>trim(f.slice(0,-1),p)).filter(u=>!rem(add(T,neg(mul(B,u,p),p),p),Q,p).length);
            requireEqual(us.length,1,"base residue uniqueness");const u=us[0],v=quotient(add(T,neg(mul(B,u,p),p),p),Q,p);
            const bins=new Map();let directPairs=[],affinePairs=[];
            for(const C of cache[j])if(cp(C,T,p)){
              const N=add(T,neg(mul(B,C,p),p),p);
              if(!rem(N,Q,p).length){const Z=quotient(N,Q,p);directPairs.push(C.join(",")+"|"+Z.join(","));}
            }
            for(const W of cache[d]){
              const C=add(u,mul(Q,W,p),p),Z=add(v,neg(mul(B,W,p),p),p);
              requireEqual(C.length-1,j,"C degree"); requireEqual(Z.length-1,n-k,"Z degree");
              requireEqual(C.at(-1),1,"C monic"); requireEqual(Z.at(-1),1,"Z monic");
              requireEqual(mul(Q,Z,p).join(","),add(T,neg(mul(B,C,p),p),p).join(","),"reflected affine equation");
              const w=cp(C,T,p)?mu(C)*mu(l<=Math.floor(n/2)?Q:Z):0;
              if(cp(C,T,p))affinePairs.push(C.join(",")+"|"+Z.join(","));
              const key=deriv(W,p).join(","), bin=bins.get(key)||{count:0,sum:0,W};
              bin.count++;bin.sum+=w;bins.set(key,bin);weights++;
              // D2 is fixed on each derivative fiber even when the parameter has minus sign.
              const D2=add(mul(B,deriv(Z,p),p),neg(mul(deriv(B,p),Z,p),p),p);
              const expected=add(add(mul(B,deriv(v,p),p),neg(mul(deriv(B,p),v,p),p),p),neg(mul(mul(B,B,p),deriv(W,p),p),p),p);
              requireEqual(D2.join(","),expected.join(","),"reflected Wronskian");
            }
            requireEqual(JSON.stringify(affinePairs.sort()),JSON.stringify(directPairs.sort()),"exact reflected pair bijection");
            requireEqual(bins.size,p**(d-t),"derivative bins");
            for(const bin of bins.values()){requireEqual(bin.count,p**t,"fiber size");affineBlock+=bin.sum;fibers++;}
            blocks++;if(l>Math.floor(n/2))upper++;
          }
          requireEqual(directBlock,affineBlock,"reflected degree block");R+=j*l*affineBlock;
        }
        requireEqual(D,R,"reflected divisor term");reindexLong+=R;
      }
      requireEqual(directLong,reindexLong,"reflected long part");
      requireEqual(short+directLong,coprimeCorr,"coprime split");split++;
    }
    rows.push({p,targets,degreeTerms,blocks,fibers,weights,upper,zeroRemainders,split});
  }
  return rows;
}
if(typeof process!=="undefined" && typeof console!=="undefined") console.log(JSON.stringify(goldbachLongReplay()));
