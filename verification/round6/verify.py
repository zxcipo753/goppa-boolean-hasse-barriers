"""Independent truth tables, ordinary symmetric matrices, binary subspaces and exact arithmetic."""
import csv
import hashlib
import itertools as it
import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb
from pathlib import Path

BASE=Path(__file__).resolve().parent
OUT=BASE/"results"


def table(name):
    with (OUT/name).open() as stream:
        return list(csv.DictReader(stream,delimiter="\t"))


def wt(x):
    return bin(x).count("1")


def rank(columns):
    pivots={}
    for x in columns:
        while x:
            i=x.bit_length()
            if i not in pivots:
                pivots[i]=x
                break
            x^=pivots[i]
    return len(pivots)


@lru_cache(None)
def layer(k,d):
    return tuple(sum(1<<i for i in a) for a in it.combinations(range(k),d))


def ball(k,u,p):
    return {p^x for j in range(u) for x in layer(k,j)}


@lru_cache(None)
def small_truth(k,d):
    return tuple(sum(1<<p for p in range(1<<k) if a&p==a) for a in layer(k,d))


def cube_rank(k,d,points):
    support=set().union(*(ball(k,d-1,p) for p in points))
    mask=sum(1<<p for p in support)
    return rank(v&mask for v in small_truth(k,d))


def slices(w,j):
    if not (0<=j<=w):
        return 0
    if j<2:
        return comb(w,j)
    return comb(w,j)-comb(w,min(j-2,w-j))


def disjoint_kernel(k,d,sizes):
    # Hilbert polynomials of independent coordinate factors, multiplied as integer polynomials.
    spectrum=[comb(k-sum(sizes),j) for j in range(k-sum(sizes)+1)]
    for w in sizes:
        new=[0]*(len(spectrum)+w)
        for i,a in enumerate(spectrum):
            for j in range(w+1):
                new[i+j]+=a*slices(w,j)
        spectrum=new
    return spectrum[d]


def check_higher():
    for row in table("higher.tsv"):
        k,d,p,q,rp,rq,both=(int(x) for x in row.values())
        assert (cube_rank(k,d,[p]),cube_rank(k,d,[q]),cube_rank(k,d,[p,q]))==(rp,rq,both)
        if not p&q:
            assert comb(k,d)-both==disjoint_kernel(k,d,[wt(p),wt(q)])
    return len(table("higher.tsv"))


def check_disjoint():
    records=table("disjoint.tsv")
    for row in records:
        k,d=int(row["k"]),int(row["d"])
        points=list(map(int,row["support_masks"].split(",")))
        assert all(a&b==0 for a,b in it.combinations(points,2))
        measured=int(row["joint_rank"])
        assert measured==cube_rank(k,d,points)==comb(k,d)-disjoint_kernel(k,d,[wt(p) for p in points])
    return len(records)


def determinant_check():
    b=5
    edges=[1<<i for i in range(b)]+list(layer(b,2))
    # Work with the ordinary symmetric matrices, then convert to the chosen training basis.
    coordinates=[(i,j) for i in range(b) for j in range(i,b)]
    def symmetric(a):
        return sum(((a>>i)&(a>>j)&1)<<l for l,(i,j) in enumerate(coordinates))
    base=[symmetric(e) for e in edges]
    matrices=[0]
    for x in base:
        matrices += [y^x for y in matrices]
    inverse={x:i for i,x in enumerate(matrices)}
    assert len(inverse)==1<<15
    trains=[inverse[symmetric(x)] for x in range(1,32)]
    identity=sum(1<<l for l,(i,j) in enumerate(coordinates) if i==j)
    held=inverse[identity]
    positions={ij:l for l,ij in enumerate(coordinates)}
    truth=[]
    for z in matrices:
        rows=[sum(((z>>positions[min(i,j),max(i,j)])&1)<<j for j in range(b)) for i in range(b)]
        truth.append(int(rank(rows)==b))
    coeff=truth[:]
    for i in range(15):
        for m in range(1<<15):
            if m&(1<<i):
                coeff[m]^=coeff[m^(1<<i)]
    assert all(wt(m)==5 for m,a in enumerate(coeff) if a)
    domain=set().union(*(ball(15,4,p) for p in trains))
    assert not any(truth[p] for p in domain) and truth[held]
    # Enumerate the degree-five evaluation rows by their nonzero monomials on the cube.
    term_index={m:i for i,m in enumerate(layer(15,5))}
    bits=[tuple(i for i in range(15) if x>>i&1) for x in range(1<<15)]
    def evaluation(x):
        v=0
        for c in it.combinations(bits[x],5):
            mono=(1<<c[0])|(1<<c[1])|(1<<c[2])|(1<<c[3])|(1<<c[4])
            v |= 1<<term_index[mono]
        return v
    tr=rank(evaluation(p) for p in sorted(domain))
    # A codeword is a quadratic Boolean function with no constant, extended by its diagonal sum.
    generators=[]
    for i,j in coordinates:
        v=sum(((a>>i)&(a>>j)&1)<<(a-1) for a in range(1,32))
        generators.append(v | ((i==j)<<31))
    code=[0]
    for v in generators:
        code += [a^v for a in code]
    dist=min(wt(x) for x in code[1:])
    measured=(32,15,5,4,dist,sum(coeff),len(domain),truth[held],tr,len(term_index)-tr)
    assert measured==tuple(int(x) for x in table("determinant.tsv")[0].values())
    return {"distance":dist,"training_rank":tr,"kernel":len(term_index)-tr,"scalar_gain":truth[held]}


def gaussian(n,k):
    p=q=1
    for i in range(k):
        p*=(1<<(n-i))-1
        q*=(1<<(k-i))-1
    return p//q


@lru_cache(None)
def tiny_state(nonpivot,d):
    words=small_truth(4,d)
    ball_mask=sum(1<<v for v in set().union(*(ball(4,d-1,p) for p in nonpivot))) if nonpivot else 0
    functions=[0]
    for word in words:
        functions += [f^word for f in functions]
    possible=0
    for truth in functions:
        if not truth&ball_mask:
            possible |= truth
    return possible


def uniform_check():
    # Classify by the dimension of the puncture; enumerate its row-reduced generator by pivot positions.
    hist=Counter()
    for d in (3,4):
        hist[d,1,-1]=gaussian(7,3)
    for piv in it.combinations(range(7),4):
        rest=[j for j in range(7) if j not in piv]
        options=[range(1<<sum(i<j for i in piv)) for j in rest]
        for vals in it.product(*options):
            weights=[wt(m)+sum(wt(m&v)%2 for v in vals) for m in range(1,16)]
            state=[tiny_state(tuple(sorted(set(vals))),d) for d in (3,4)]
            for h in range(16):
                delta=min(w+(wt(m&h)%2) for m,w in enumerate(weights,1))
                for d,s in zip((3,4),state):
                    hist[d,delta,(s>>h)&1] += 1
    reference={(int(a["d"]),int(a["distance"]),int(a["scalar_dimension"])):int(a["codes"])
               for a in table("uniform.tsv")}
    assert hist==reference
    assert all(sum(v for (degree,_,_),v in hist.items() if degree==d)==gaussian(8,4) for d in (3,4))
    return gaussian(8,4)


def dense_check():
    first=table("roots.tsv")
    assert first==table("coefficients.tsv")
    I=(32**6-32**3-32**2+32)//6
    result={}
    for L in (31,32):
        counts={int(r["rank"]):int(r["irreducibles"]) for r in first if int(r["L"])==L}
        assert sum(counts.values())==I
        fail=Fraction(I-counts[30],I)
        result[str(L)]={"total":I,"failed_probability":str(fail),"full_rank":counts[30]}
    return result


def main():
    k,n,s=32768,131072,13312
    constraints=(n-1)*sum(comb(k,j) for j in range(5))
    projected=comb(s,6)
    assert constraints==6296056365700692598783 < projected==7720366641882441490944
    assert 6*((n+4)//5-1)>n-1 and 9*k//512-17-1==558
    report={"dense_rank":dense_check(),"higher_rank_rows":check_higher(),"multiblock_rows":check_disjoint(),
            "determinant":determinant_check(),"uniform_codes_per_degree":uniform_check(),
            "uniform_finite_bound":{"k":k,"n":n,"s":s,"row_bound":constraints,
                                    "projected_dimension":projected,"exception_less_than":"2^-557"}}
    report["sha256"]={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(OUT.glob("*.tsv"))}
    (OUT/"verification.json").write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
    print(json.dumps({k:v for k,v in report.items() if k!="sha256"},sort_keys=True))


if __name__=="__main__":
    main()
