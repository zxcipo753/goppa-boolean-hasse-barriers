"""Exact rational moments and finite exceptional probabilities. All output is local."""
import csv
from collections import defaultdict
from fractions import Fraction as F
from math import comb
from pathlib import Path

here = Path(__file__).resolve().parent
out = here/"results"
def read(path):
    with path.open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))

def dyadic_exponent(x):
    """Largest e >= 0 giving min(1,x) <= 2**(-e)."""
    if x >= 1:
        return 0
    e = x.denominator.bit_length()-x.numerator.bit_length()
    return e - ((x.numerator << e) > x.denominator)

def moments():
    by = defaultdict(dict)
    data = read(out/"polynomials.tsv")
    assert data == read(out/"roots.tsv")
    original = read(out/"sextic-coefficients.tsv")
    assert original == read(out/"sextic-roots.tsv")
    for row in data + [dict(x, q=32, t=6) for x in original]:
        q,t,L,r,mass=(int(row[j]) for j in ("q","t","L","rank","irreducibles"))
        by[q,t,L][r]=mass
    with (out/"moments.tsv").open("w") as file:
        print("q\tt\tL\tgap\tirreducibles\tmoment\tbenchmark\tiid_moment\tincidences\tcentered_excess\tdegree_budget\tbudget_fraction",file=file)
        for (q,t,L),dist in sorted(by.items()):
            r=(q.bit_length()-1)*t
            N=sum(dist.values())
            base={2:q*q-q, 3:q**3-q, 4:q**4-q**2, 6:q**6-q**3-q**2+q}[t]//t
            assert base == N
            weight=sum(mass*(1<<(r-rank)) for rank,mass in dist.items())
            moment=F(weight,N)
            gap=L-r
            pairs=(weight<<gap)-N
            centered=pairs-N*((1<<gap)-1)
            assert centered>=0 and moment-1==F(centered,N<<gap)
            budget=sum(comb(L,w)*((w-1)//(2*t)) for w in range(1,L+1))
            assert pairs <= budget
            print(q,t,L,gap,N,moment,1+F(1,1<<gap),1+F((1<<r)-1,1<<L),pairs,centered,budget,F(pairs,budget),sep="\t",file=file)

def finite():
    with (out/"finite.tsv").open("w") as file:
        print("n\tk\tm\tt\tB\th\tL\tL_minus_r\tboth_exponent\tcubic_only_exponent",file=file)
        for n,m,t in [(3488,12,64),(4608,13,96),(6688,13,128),(6960,13,119),(8192,13,128)]:
            r=m*t; q=1<<m; h=2*t; characters=(1<<r)-1
            full=1-F(characters,1<<n)
            held_alt=F((1<<h)-sum(comb(h,j) for j in range(t+1)),(q-1)**t)
            held_uni=F((1<<h)-1,1<<r)
            four=F(characters,1)*(F(4,1<<(n//4))+F(comb(n,4),1<<(n-4)))
            cub=dyadic_exponent((2*four+held_alt+held_uni)/full)
            for B in (2,3):
                L=n//(B+1)
                rare=F(characters*(2*L+B),1<<L)
                e=dyadic_exponent((2*rare+held_alt+held_uni)/full)
                print(n,n-r,m,t,B,h,L,L-r,e,cub,sep="\t",file=file)
def dense_windows():
    def irreducibles(q,t):
        primitive=[0]*(t+1)
        for j in range(1,t+1):
            primitive[j]=q**j-sum(primitive[d] for d in range(1,j) if j%d==0)
        return primitive[t]//t
    with (out/"dense.tsv").open("w") as file:
        print("n\tk_design\tm\tt\ts\tlog2_moment_sixteenths\tmean_outside_ceiling\toutside_at_failure_2^-40",file=file)
        for n,m,t in [(3488,12,64),(4608,13,96),(6688,13,128),(6960,13,119),(8192,13,128)]:
            r=m*t
            I=irreducibles(1<<m,t)
            Mr=1+F(1<<r,2*t*I)*(F(r,2)-1+F(1,1<<r))
            sixteenth=Mr**16
            p=sixteenth.numerator.bit_length()-sixteenth.denominator.bit_length()
            if (sixteenth.denominator<<p)<sixteenth.numerator:
                p+=1
            for s in (3,4):
                rate=F(1,s)-F(r,n)
                ceiling=lambda x: min(n, -(-x.numerator//x.denominator))
                mean=ceiling(F(p,16)/rate) if rate>0 else "NA"
                high=ceiling((F(p,16)+40)/rate) if rate>0 else "NA"
                print(n,n-r,m,t,s,p,mean,high,sep="\t",file=file)

def uniform_window():
    n,k = 131072,32768
    s = k//3
    tail = (1<<s)*F(3,4)**k
    full = 1-F((1<<k)-1,1<<n)
    with (out/"uniform.tsv").open("w") as file:
        print("n\tk\td_max\tu_max\ts\tindependent_draws\tlayer_cap\tfailure_exponent",file=file)
        for last,cap in [(64,F(1,2)),(80,F(7,9))]:
            for degree in range(3,last+1):
                ratio=F((n-1)*sum(comb(k,j) for j in range(degree-1)),comb(k,degree))
                assert ratio <= cap
            ell=s//last
            bound=(last-2)*n*(tail+cap**ell)/full
            print(n,k,last,last-1,s,ell,cap,dyadic_exponent(bound),sep="\t",file=file)

if __name__=="__main__":
    moments()
    finite()
    uniform_window()
    dense_windows()
