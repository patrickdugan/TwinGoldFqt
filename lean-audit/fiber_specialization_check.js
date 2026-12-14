"use strict";
// Independent finite prime-field arithmetic; no Lean or resultant library.
function replayFiberSpecialization(reflected=false) {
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
  const sample=(a,k)=>a.length<=k?a:Array.from({length:k},(_,i)=>a[Math.floor(i*(a.length-1)/(k-1))]);
  const out=[];
  for(const p of [3,5]){
    const ps=primes(p,4);
    const counts={p,blocks:0,lower:0,upper:0,fibers:0,regular:0,zero:0,points:0,complete:0,completePoints:0,emptyModulus:0,nonmonicShifts:0,repeatedShifts:0,zeroScalar:0};
    if(reflected)Object.assign(counts,{negativeSigns:0,zeroRemainders:0,surjective:0});
    for(const n of [2,3,4])for(let j=Math.floor(101*n/200)+1;j<=n;j++)for(let l=0;l<=n;l++){
      const k=l<=Math.floor(n/2)?l:n-l,d=j-k;
      assert(d>0,"long dimension");
      const all=monics(p,d),groups=new Map();
      for(const W of all){const key=String(deriv(W,p));if(!groups.has(key))groups.set(key,[]);groups.get(key).push(W)}
      for(const remainder of [[0],[1],[2],[0,1],[1,1],[0,0,1],[1,0,2]].filter(h=>deg(h)<n&&(reflected||!zero(h)))){
        const h=reflected?plus(remainder,Array(n).fill(0).concat(2),p):remainder;
        const eligible=[];
        for(const B of monics(p,n-j))for(const Q of monics(p,k))
          if(coprime(B,h,ps,p)&&coprime(Q,h,ps,p)&&coprime(B,Q,ps,p))eligible.push([B,Q]);
        for(const [monicB,Q] of sample(eligible,3)){
          const B=reflected?neg(monicB,p):monicB;
          if(reflected&&zero(remainder))counts.zeroRemainders++;
          const us=residues(p,k).filter(u=>divides(Q,plus(h,mul(B,u,p),p),p));
          assert(us.length===1,"unique base point");
          const u=us[0],v=div(plus(h,mul(B,u,p),p),Q,p)[0];
          assert(eq(sub(mul(Q,v,p),mul(B,u,p),p),h),"base equation");
          counts.blocks++;counts[l<=Math.floor(n/2)?"lower":"upper"]++;
          if(h[deg(h)]!==1)counts.nonmonicShifts++;
          if(factor(h,ps,p).some(x=>x.e>1))counts.repeatedShifts++;
          for(const Ws of sample([...groups.values()],3)){
            counts.fibers++;
            const W0=Ws[0],Zs=residues(p,Math.ceil(d/p));
            const im=Zs.map(Z=>plus(W0,power(Z,p,p),p));
            assert(im.length===Ws.length&&new Set(im.map(String)).size===Ws.length&&Ws.every(W=>im.some(A=>eq(A,W))),"exact restricted fiber");
            const D1=D(Q,u,W0,p),D2=l<=Math.floor(n/2)?[1]:D(B,v,W0,p);
            const weight=W=>{
              const f=plus(u,mul(Q,W,p),p),g=plus(v,mul(B,W,p),p);
              assert(deg(f)===j&&f[j]===1&&deg(g)===n-k&&g[n-k]===1,"actual monic degrees");
              assert(coprime(Q,f,ps,p)&&coprime(B,g,ps,p),"affine coprimality");
              assert(eq(D1,D(Q,u,W,p))&&(l<=Math.floor(n/2)||eq(D2,D(B,v,W,p))),"fixed derivative numerators");
              return (coprime(f,h,ps,p)?1:0)*mu(f,ps,p)*(l<=Math.floor(n/2)?mu(Q,ps,p):mu(g,ps,p));
            };
            const direct=Ws.reduce((a,W)=>a+weight(W),0);
            if(zero(D1)||zero(D2)){assert(Ws.every(W=>weight(W)===0),"zero fiber");counts.zero++;continue}
            counts.regular++;
            const S=support([D1,D2,h],ps,p),M=S.reduce((a,P)=>mul(a,P,p),[1]);
            let second;
            if(l<=Math.floor(n/2))second=mu(Q,ps,p);
            else if(reflected){
              // D2 in the common CRT variable uses -B. Pellet uses monic B and -W.
              const actual=D(monicB,v,neg(W0,p),p);
              assert(eq(neg(D2,p),actual),"reflected numerator");
              const sign=factor(actual,ps,p).reduce((a,{P,e})=>
                divides(P,monicB,p)?a:a*localChi([p-1],P,p)**e,1);
              if(sign<0)counts.negativeSigns++;
              second=sign*constantFactor(monicB,v,neg(W0,p),actual,n-k,S,ps,p);
            }else second=constantFactor(B,v,W0,D2,n-k,S,ps,p);
            const c=constantFactor(Q,u,W0,D1,j,S,ps,p)*second;
            assert(deg(D1)+deg(D2)+deg(h)<=3*n,"conductor degree budget");
            assert(Math.abs(c)<=1,"bounded arithmetic scalar");if(!c)counts.zeroScalar++;
            let restricted=0;
            for(const Z of Zs){
              const val=S.reduce((a,P)=>a*localAt(P,Q,B,u,v,h,W0,D1,D2,Z,ps,p),1);
              assert(weight(plus(W0,power(Z,p,p),p))===c*val,"pointwise actual branch");
              restricted+=val;counts.points++;
            }
            assert(direct===c*restricted,"exact normalized restricted mean numerator");
            if(p**deg(M)<=625){
              const tables=S.map(P=>new Map(residues(p,deg(P)).map(x=>[String(x),localAt(P,Q,B,u,v,h,W0,D1,D2,x,ps,p)])));
              const localNumerator=tables.reduce((a,T)=>a*[...T.values()].reduce((s,x)=>s+x,0),1);
              const localDenominator=tables.reduce((a,T)=>a*T.size,1);
              const tuples=new Set();let completeNumerator=0;
              for(const Z of residues(p,deg(M))){
                const tuple=S.map(P=>String(rem(Z,P,p)));
                const key=JSON.stringify(tuple);
                assert(!tuples.has(key),"CRT injectivity");
                tuples.add(key);
                completeNumerator+=tables.reduce((a,T,i)=>a*T.get(tuple[i]),1);
              }
              assert(tuples.size===localDenominator&&localDenominator===p**deg(M),"CRT bijection cardinality");
              assert(completeNumerator===localNumerator,"exact complete quotient mean numerator");
              if(reflected&&deg(M)<=Math.ceil(d/p)){
                assert(restricted*localDenominator===localNumerator*Zs.length,"surjective means");
                counts.surjective++;
              }
              counts.complete++;counts.completePoints+=tuples.size;if(!S.length)counts.emptyModulus++;
            }
          }
        }
      }
    }
    out.push(counts);
  }
  return out;
}
console.log(JSON.stringify(replayFiberSpecialization(),null,2));
const reflected=replayFiberSpecialization(true);
if(!reflected.some(c=>c.negativeSigns&&c.surjective&&c.zeroRemainders))
  throw Error("missing reflected coverage");
console.log(JSON.stringify({reflected}));
