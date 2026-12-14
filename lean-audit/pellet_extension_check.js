"use strict";
// Independent exact arithmetic, no Lean or resultant library.
function replayPellet() {
  const assert=(ok,label)=>{if(!ok)throw Error(label)};
  const mod=(x,p)=>((x%p)+p)%p;
  const trim=a=>{a=a.slice();while(a.length>1&&!a[a.length-1])a.pop();return a.length?a:[0]};
  const zero=a=>a.length===1&&a[0]===0;
  function mul(a,b,p){const c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j],p);return trim(c)}
  function add(a,b,p){return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]||0)+(b[i]||0),p)))}
  function div(a,b,p){let r=trim(a);const out=Array(Math.max(1,r.length-b.length+1)).fill(0);assert(b[b.length-1]===1,"monic modulus");while(!zero(r)&&r.length>=b.length){const k=r.length-b.length,v=r[r.length-1];out[k]=v;for(let i=0;i<b.length;i++)r[i+k]=mod(r[i+k]-v*b[i],p);r=trim(r)}return [trim(out),r]}
  const rem=(a,b,p)=>div(a,b,p)[1];
  function pow(a,e,b,p){let r=[1];a=rem(a,b,p);while(e){if(e%2)r=rem(mul(r,a,p),b,p);a=rem(mul(a,a,p),b,p);e=Math.floor(e/2)}return r}
  function ipow(a,e,p){let r=1;while(e){if(e%2)r=mod(r*a,p);a=mod(a*a,p);e=Math.floor(e/2)}return r}
  function monics(p,n){return Array.from({length:p**n},(_,k)=>{const a=[];for(let i=0;i<n;i++){a.push(k%p);k=Math.floor(k/p)}return [...a,1]})}
  function primes(p,n){let ps=[];for(let d=1;d<=n;d++)for(const f of monics(p,d))if(!ps.some(P=>2*(P.length-1)<=d&&zero(rem(f,P,p))))ps.push(f);return ps}
  function factor(f,ps,p){const lc=f[f.length-1];assert(lc!==0,"nonzero f");let r=trim(f.map(v=>mod(v*ipow(lc,p-2,p),p)));const fs=[];for(const P of ps){if(P.length>r.length)break;let e=0;while(r.length>=P.length){const [t,s]=div(r,P,p);if(!zero(s))break;r=t;e++}if(e)fs.push({P,e});if(r.length===1)break}assert(r.length===1&&r[0]===1,"complete factorization");return fs}
  function resultant(f,g,fs,p){let R=ipow(f[f.length-1],g.length-1,p);for(const {P,e} of fs){const d=P.length-1,z=pow(g,(p**d-1)/(p-1),P,p);assert(z.length===1,"norm descends");R=mod(R*ipow(z[0],e,p),p)}return R}
  const derivative=(f,p)=>trim(f.slice(1).map((v,i)=>mod(v*(i+1),p)));
  function chi(x,p){return x===0?0:(ipow(x,(p-1)/2,p)===1?1:-1)}
  function field(p,m,ps){const P=ps.find(x=>x.length===m+1);assert(P,"extension modulus");
    const dec=k=>{const a=[];for(let i=0;i<m;i++){a.push(k%p);k=Math.floor(k/p)}return trim(a)};
    const enc=a=>a.reduce((s,v,i)=>s+v*p**i,0);
    const plus=(a,b)=>enc(add(dec(a),dec(b),p));
    const neg=a=>enc(dec(a).map(v=>mod(-v,p)));
    const times=(a,b)=>enc(rem(mul(dec(a),dec(b),p),P,p));
    function power(a,e){let r=1;while(e){if(e%2)r=times(r,a);a=times(a,a);e=Math.floor(e/2)}return r}
    function evalp(f,a){let r=0;for(let i=f.length-1;i>=0;i--)r=plus(times(r,a),f[i]);return r}
    return {P,plus,neg,times,power,evalp,size:p**m}
  }
  const results=[];
  for(const [p,m] of [[3,2],[3,3],[3,4],[5,2],[5,3],[7,2]]){
    const max=4,ps=primes(p,max),F=field(p,m,ps),all=Array.from({length:max+1},(_,n)=>monics(p,n)).flat();
    let tested=0,squarefree=0,repeated=0,rootProducts=0,cycles=0,detSigns=0,pellet=0,reciprocity=0,shared=0,nonmonic=0,zeroDer=0;
    for(const f of all){
      const fs=factor(f,ps,p);
      if(!fs.every(({P})=>m%(P.length-1)===0))continue;
      const n=f.length-1,k=fs.length,mu=fs.some(x=>x.e>1)?0:(k%2?-1:1),df=derivative(f,p),R=resultant(f,df,fs,p);
      if(zero(df))zeroDer++;
      const roots=Array.from({length:F.size},(_,i)=>i).filter(x=>F.evalp(f,x)===0);
      assert(roots.length===fs.reduce((s,{P})=>s+P.length-1,0),"root cardinality");
      let Rdirect=1;
      for(const x of roots){const fac=fs.filter(({P})=>F.evalp(P,x)===0);assert(fac.length===1,"root belongs to one irreducible");Rdirect=F.times(Rdirect,F.power(F.evalp(df,x),fac[0].e))}
      assert(Rdirect===R,"norm vs full derivative root product");rootProducts++;
      const perm=roots.map(x=>roots.indexOf(F.power(x,p)));assert(perm.every(i=>i>=0)&&new Set(perm).size===roots.length,"Frobenius perm");
      let visited=new Set(),count=0;for(let i=0;i<perm.length;i++)if(!visited.has(i)){count++;let j=i;while(!visited.has(j)){visited.add(j);j=perm[j]}}
      assert(count===k,"Frobenius cycles vs distinct factors");cycles++;
      const disc=mod(ipow(p-1,n*(n-1)/2,p)*R,p);
      if(mu!==0){
        squarefree++;
        assert(roots.length===n,"squarefree root count");
        let V=1,inv=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){V=F.times(V,F.plus(roots[j],F.neg(roots[i])));if(perm[i]>perm[j])inv++}
        assert(F.times(V,V)===disc,"signed derivative norm vs squared Vandermonde");
        assert((inv%2?-1:1)===((n-k)%2?-1:1),"permutation sign");assert(chi(disc,p)===(inv%2?-1:1),"Euler sign");detSigns++;
      }else{repeated++;assert(R===0,"repeated norm zero")}
      assert(mu===(n%2?-1:1)*chi(disc,p),"Pellet identity");pellet++;tested++;
    }
    // Separate pairs, including constants, shared roots and nonmonic inputs.
    for(let i=0;i<Math.min(all.length,180);i++){
      const a=all[(i*17+3)%all.length],b=i%4===0?a:all[(i*43+11)%all.length];
      const f=a.map(v=>mod(v*(1+i%(p-1)),p)),g=b.map(v=>mod(v*(1+(i+1)%(p-1)),p));
      const fs=factor(f,ps,p),gs=factor(g,ps,p),Rf=resultant(f,g,fs,p),Rg=resultant(g,f,gs,p);
      assert(Rf===mod(ipow(p-1,(f.length-1)*(g.length-1),p)*Rg,p),"resultant reciprocity");
      if(fs.some(x=>gs.some(y=>String(x.P)===String(y.P))))shared++;
      if(f[f.length-1]!==1||g[g.length-1]!==1)nonmonic++;
      reciprocity++;
    }
    results.push({p,m,modulus:F.P,tested,squarefree,repeated,rootProducts,cycles,detSigns,pellet,reciprocity,shared,nonmonic,zeroDer});
  }
  return results;
}
console.log(JSON.stringify(replayPellet(),null,2));
