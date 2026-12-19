"""Produce untrusted short-vector hints. Both the residues and the rows must
subsequently pass Lean kernel verification. Requires Python and python-flint."""
from argparse import ArgumentParser
from pathlib import Path
from time import monotonic
import sys,json,math
from flint import fmpz as Z, fmpz_mat as Mat

def minus_log(p,b):
    t=Z(1-p if p%4==1 else 1+p)
    N=b//2+b.bit_length()+6
    def split(a,c):
        if c-a==1: return Z(1),Z(a),t
        mid=(a+c)//2
        A,B,C=split(a,mid)
        D,E,F=split(mid,c)
        return A*E+B*C*D,B*E,C*F
    A,B,_=split(1,N+1)
    v=N-N.bit_count()
    M=Z(1)<<b
    assert (A>>v)<<v == A and (B>>v)%2
    return ((A>>v)*(t>>2)*pow(B>>v,-1,M))%M

def reduce_rows(B,b):
    d=B.nrows()
    h=max(0,b//d-160)
    if not h: return B.lll(delta=0.90)
    T=Mat(d,d,[z>>h for z in B.entries()])
    _,H=T.lll(delta=0.90,transform=True)
    return H*B

def kernel(w,b,acc):
    d=w.nrows()
    if b <= 240:
        wp=w.entries()
        i=next(j for j in range(d) if wp[j]%2)
        N=Z(1)<<b
        a=pow(wp[i],-1,N)
        B=Mat(d,d)
        for j in range(d):
            B[j,j]=1
            B[j,i]=(-wp[j]*a+N//2)%N-N//2
        B[i,i]=N
        return B.lll(delta=0.90)
    half=b//2
    N=Z(1)<<half
    B=kernel(Mat(d,1,[x%N for x in w.entries()]),half,acc)
    lifted=(B*w).entries()
    assert all(x%N==0 for x in lifted)
    v=Mat(d,1,[(x>>half)%(Z(1)<<(b-half)) for x in lifted])
    C=kernel(v,b-half,acc+half)
    R=reduce_rows(C*B,b)
    if b>=8192:
        maxbit=max(abs(x).bit_length() for x in R.entries())
        print(f"{monotonic()-stamp:.2f}s | up to {acc+b} | block={b}, max={maxbit}",flush=True)
    return R

def make(out,b,P):
    ps=[p for p in range(3,P+1,2) if all(p%j for j in range(3,math.isqrt(p)+1,2))]
    print(b,P,len(ps),flush=True)
    log=out.with_suffix('.residues.json')
    if log.exists():
        R=json.loads(log.read_text())
        assert R["b"]==b and R["primes"]==ps
        vals=[Z(x,16) for x in R['v']]
    else:
        vals=[(-minus_log(p,b))%(Z(1)<<b) for p in ps]
        log.write_text(json.dumps(dict(b=b,primes=ps,v=[x.str(16) for x in vals]),separators=(',',':')))
    w=Mat(len(ps),1,vals)
    print(f"log values ready {monotonic()-stamp:.2f}s",flush=True)
    B=kernel(w,b,0)
    assert all(x%(Z(1)<<b)==0 for x in (B*w).entries())
    rows=[[x.str(16) for x in row] for row in B.tolist()]
    out.write_text(json.dumps(dict(primes=ps,b=b,basis=rows),separators=(',',':')))
    print("wrote",out,flush=True)

if __name__=='__main__':
    stamp=monotonic()
    ap=ArgumentParser()
    ap.add_argument('file',type=Path)
    ap.add_argument('b',type=int)
    ap.add_argument('P',type=int)
    args=ap.parse_args()
    make(args.file,args.b,args.P)
