"use strict";
// Independent finite prime-field arithmetic; no Lean or resultant library.
function replayFiberPointwise() {
  const assert=(ok,label)=>{if(!ok)throw Error(label)};
  const mod=(a,p)=>(a%p+p)%p;
  const trim=a=>{a=a.slice();while(a.length>1&&!a[a.length-1])a.pop();return a.length?a:[0]};
  const zero=a=>a.length===1&&a[0]===0, deg=a=>a.length-1;
  const eq=(a,b)=>String(a)===String(b);
  const plus=(a,b,p)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]||0)+(b[i]||0),p)));
  const neg=(a,p)=>trim(a.map(x=>mod(-x,p)));
  function mul(a,b,p){let c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j],p);return trim(c)}
  function power(a,n,p){let r=[1];while(n){if(n%2)r=mul(r,a,p);a=mul(a,a,p);n=Math.floor(n/2)}return r}
  function ipow(a,n,p){let r=1;while(n){if(n%2)r=mod(r*a,p);a=mod(a*a,p);n=Math.floor(n/2)}return r}
  function div(a,b,p){assert(b[deg(b)]===1,"monic modulus");let r=trim(a),s=Array(Math.max(1,a.length-b.length+1)).fill(0);while(!zero(r)&&deg(r)>=deg(b)){const k=deg(r)-deg(b),c=r[deg(r)];s[k]=c;for(let i=0;i<b.length;i++)r[i+k]=mod(r[i+k]-c*b[i],p);r=trim(r)}return [trim(s),r]}
  const rem=(a,b,p)=>div(a,b,p)[1], divides=(P,f,p)=>zero(rem(f,P,p));
  function qpow(a,n,P,p){let r=[1];a=rem(a,P,p);while(n){if(n%2)r=rem(mul(r,a,p),P,p);a=rem(mul(a,a,p),P,p);n=Math.floor(n/2)}return r}
  function residues(p,d){return Array.from({length:p**d},(_,k)=>{let a=[];for(let i=0;i<d;i++){a.push(k%p);k=Math.floor(k/p)}return trim(a)})}
  function monics(p,d){return Array.from({length:p**d},(_,k)=>{let a=[];for(let i=0;i<d;i++){a.push(k%p);k=Math.floor(k/p)}return [...a,1]})}
  function primes(p,d){let out=[];for(let j=1;j<=d;j++)for(const P of monics(p,j))if(!out.some(Q=>2*deg(Q)<=j&&divides(Q,P,p)))out.push(P);return out}
  function factor(f,ps,p){assert(!zero(f),"factor nonzero");let r=trim(f.map(x=>mod(x*ipow(f[deg(f)],p-2,p),p))),a=[];for(const P of ps){if(2*deg(P)>deg(r))break;let e=0;while(divides(P,r,p)){r=div(r,P,p)[0];e++;if(deg(r)===0)break}if(e)a.push({P,e})}if(deg(r)>0)a.push({P:r,e:1});return a}
  function coprime(f,g,ps,p){return !factor(g,ps,p).some(({P})=>divides(P,f,p))}
  const chi=(a,p)=>a===0?0:ipow(a,(p-1)/2,p)===1?1:-1;
  function mu(f,ps,p){const fs=factor(f,ps,p);return fs.some(x=>x.e>1)?0:(-1)**fs.length}
  const deriv=(a,p)=>trim(a.slice(1).map((c,i)=>mod((i+1)*c,p)));
  const sub=(a,b,p)=>plus(a,neg(b,p),p);
  const D=(A,u,W,p)=>{const f=plus(u,mul(A,W,p),p);return sub(mul(A,deriv(f,p),p),mul(deriv(A,p),f,p),p)};
  function res(f,g,ps,p){let x=ipow(f[deg(f)],deg(g),p);for(const {P,e} of factor(f,ps,p)){const z=qpow(g,(p**deg(P)-1)/(p-1),P,p);assert(deg(z)===0,"norm descends");x=mod(x*ipow(z[0],e,p),p)}return x}
  function localChi(a,P,p){a=rem(a,P,p);if(zero(a))return 0;const v=qpow(a,(p**deg(P)-1)/2,P,p);assert(eq(v,[1])||eq(v,[p-1]),"Euler criterion");return eq(v,[1])?1:-1}
  function constantFactor(A,u,W0,D,n,S,ps,p){
    const den=mod((-1)**(n*deg(A))*res(A,u,ps,p),p);
    assert(den!==0,"nonzero denominator");
    const base=mod((-1)**(n*(n-1)/2+n*deg(D))*ipow(den,p-2,p),p);
    const fs=factor(D,ps,p);
    return (-1)**n*chi(base,p)*chi(D[deg(D)],p)**n*S.reduce((s,P)=>s*localChi(divides(P,A,p)?u:A,P,p)**(fs.find(x=>eq(x.P,P))?.e||0),1)
  }
  function root(P,A,u,W0,p){
    if(divides(P,A,p))return [0];
    const t=plus(rem(W0,P,p),rem(mul(rem(u,P,p),qpow(A,p**deg(P)-2,P,p),p),P,p),p);
    return neg(qpow(t,p**(deg(P)-1),P,p),p)
  }
  function localAt(P,Q,B,u,v,h,W0,D1,D2,Z,ps,p){
    const a=root(P,Q,u,W0,p),b=root(P,B,v,W0,p),z=rem(Z,P,p);
    const e=divides(P,Q,p)?0:factor(D1,ps,p).find(x=>eq(x.P,P))?.e||0;
    const f=divides(P,B,p)?0:factor(D2,ps,p).find(x=>eq(x.P,P))?.e||0;
    return divides(P,h,p)&&eq(z,a)?0:localChi(sub(z,a,p),P,p)**e*localChi(sub(z,b,p),P,p)**f
  }
  function support(polys,ps,p){const map=new Map;for(const f of polys)for(const {P} of factor(f,ps,p))map.set(String(P),P);return [...map.values()]}
  const out=[];
  for(const p of [3,5,7]){
    const ps=primes(p,4), As=[[1],[0,1],[1,1],[0,0,1],[1,2,1],[1,0,1]];
    let families=0,fibers=0,points=0,regular=0,zeroWronskian=0,gates=0,coefficientPrimes=0,evenPowers=0,zeroConstants=0,distinctDerivatives=0;
    for(const Q of As)for(const B of As){
      if(!coprime(Q,B,ps,p))continue;
      for(const u of residues(p,deg(Q)).slice(0,4))for(const v of residues(p,deg(B)).slice(0,4)){
        if(!eq(Q,[1]) && (zero(u) || !coprime(Q,u,ps,p)))continue;
        if(!eq(B,[1]) && (zero(v) || !coprime(B,v,ps,p)))continue;
        const h=sub(mul(Q,v,p),mul(B,u,p),p);
        if(zero(h)||!coprime(Q,h,ps,p)||!coprime(B,h,ps,p))continue;
        families++;
        for(const d of [1,2,3,4]){
          const all=monics(p,d), Zs=residues(p,Math.ceil(d/p));
          const chosen=[...new Map([0,1,Math.floor(all.length/2),all.length-1].map(i=>[String(all[i]),all[i]])).values()];
          for(const W0 of chosen){
            const der=deriv(W0,p), images=Zs.map(Z=>plus(W0,power(Z,p,p),p));
            assert(images.every(W=>deg(W)===d&&eq(deriv(W,p),der)),"same derivative");
            assert(new Set(images.map(String)).size===Zs.length,"injective power map");
            const direct=all.filter(W=>eq(deriv(W,p),der));
            assert(new Set(images.map(String)).size===direct.length&&direct.every(W=>images.some(A=>eq(A,W))),"exact fiber");
            fibers++;distinctDerivatives+=direct.length;
            const D1=D(Q,u,W0,p),D2=D(B,v,W0,p);
            for(const branch of ["lower","upper"]){
              const DD2=branch==="lower"?[1]:D2;
              if(zero(D1)||zero(DD2)){
                for(const W of images){const f=plus(u,mul(Q,W,p),p),g=plus(v,mul(B,W,p),p);
                  assert(mu(f,ps,p)*(branch==="lower"?mu(Q,ps,p):mu(g,ps,p))===0,"zero Wronskian vanishes");zeroWronskian++}
                continue;
              }
              regular++;
              const S=support([D1,DD2,h],ps,p);
              const c1=constantFactor(Q,u,W0,D1,d+deg(Q),S,ps,p);
              const c2=branch==="lower"?mu(Q,ps,p):constantFactor(B,v,W0,DD2,d+deg(B),S,ps,p);
              const scalar=c1*c2;assert(Math.abs(scalar)<=1,"scalar bound");if(!scalar)zeroConstants++;
              for(const Z of Zs){
                const W=plus(W0,power(Z,p,p),p),f=plus(u,mul(Q,W,p),p),g=plus(v,mul(B,W,p),p);
                assert(eq(D1,D(Q,u,W,p))&&eq(D2,D(B,v,W,p)),"Wronskian fixed");
                const gate=coprime(f,h,ps,p)?1:0;if(!gate)gates++;
                for(const P of S)if(divides(P,h,p))assert(divides(P,f,p)===eq(rem(Z,P,p),root(P,Q,u,W0,p)),"actual shift exclusion");
                for(const P of S){
                  const e1=factor(D1,ps,p).find(x=>eq(x.P,P))?.e||0,e2=factor(DD2,ps,p).find(x=>eq(x.P,P))?.e||0;
                  if((e1&&divides(P,Q,p))||(e2&&divides(P,B,p)))coefficientPrimes++;
                  if((e1>0&&e1%2===0)||(e2>0&&e2%2===0))evenPowers++;
                }
                const local=S.reduce((s,P)=>s*localAt(P,Q,B,u,v,h,W0,D1,DD2,Z,ps,p),1);
                const expected=gate*mu(f,ps,p)*(branch==="lower"?mu(Q,ps,p):mu(g,ps,p));
                assert(expected===scalar*local,"pointwise local product");points++;
              }
            }
          }
        }
      }
    }
    out.push({p,families,fibers,points,regular,zeroWronskian,gates,coefficientPrimes,evenPowers,zeroConstants,enumeratedFiberPoints:distinctDerivatives});
  }
  return out;
}
console.log(JSON.stringify(replayFiberPointwise(),null,2));
