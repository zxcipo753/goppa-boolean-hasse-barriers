"""Small abstract checks of the proofs. All inputs are generated finite sets."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod

def weight(word):
    return bin(word).count('1')

def insert(pivots, word):
    while word:
        bit = word.bit_length() - 1
        if bit not in pivots:
            pivots[bit] = word
            return True
        word ^= pivots[bit]
    return False

@lru_cache(None)
def compression(k, family):
    if not k:
        return family
    half = 1 << (k-1)
    low, high = family & ((1 << half)-1), family >> half
    return compression(k-1, low | high) | (compression(k-1, low & high) << half)

def cube_checks():
    k = 4
    monomials = [sum(1 << p for p in range(1 << k) if p & a == a) for a in range(1 << k)]
    families = set()
    for z in range(1 << (1 << k)):
        basis, greedy = {}, 0
        for a, values in enumerate(monomials):
            if insert(basis, values & z):
                greedy |= 1 << a
        expected = compression(k, z)
        if greedy != expected or len(basis) != weight(z):
            raise ArithmeticError(("compression",z))
        families.add(greedy)
    tests = 0
    for D in families:
        good = [x for x in range(1 << k) if D >> x & 1]
        for x in good:
            assert all((x & (1 << i) == 0 or x ^ (1 << i) in good) for i in range(k))
        sizes = [sum(weight(a)==j for a in good) for j in range(k+1)]
        for d in range(1,k+1):
            for j in range(d,k+1):
                l = j//d
                assert sizes[j]*comb(k,d)**l <= comb(k,j)*sizes[d]**l
                tests += 1
    assert len(families) == 168
    print(f"Cube(4): recursive compression and direct evaluation bases agree on {1 << (1<<k)} point sets.")
    print(f"All {tests} layer bounds across {len(families)} hereditary families passed.")

def parity(word, check):
    total = 0
    for i, label in enumerate(check):
        if word >> i & 1:
            total ^= label
    return total

def enumeration_generator(check):
    pivots, rows = {}, []
    for c in range(1, 1 << len(check)):
        if parity(c,check)==0 and insert(pivots,c):
            rows.append(c)
    return [sum(((c>>i)&1)<<j for j,c in enumerate(rows)) for i in range(len(check))], len(rows)

def systematic_generator(check):
    # Pick physical check pivots, then express each other label using exactly those pivots.
    reps, pivots, rows = {0:0}, set(), []
    for i,h in enumerate(check):
        if h not in reps:
            pivots.add(i)
            reps.update({v^h: a|(1<<i) for v,a in list(reps.items())})
    for j,h in enumerate(check):
        if j not in pivots:
            rows.append((1<<j)|reps[h])
    return [sum(1<<j for j,c in enumerate(rows) if c & (1<<i)) for i in range(len(check))],len(rows)

def column_gradient_rank(points,k):
    # Column expansion in the ring F_2[z]/(z^2), retaining all k linear coefficients together.
    basis = {}
    for mon in combinations_with_replacement(range(k),3):
        word = 0
        for i,p in enumerate(points):
            value, gradient = 1, 0
            for j in mon:
                bit = p>>j & 1
                gradient, value = (gradient if bit else 0) ^ (value<<j), value & bit
            word |= gradient << (i*k)
        insert(basis,word)
    return len(basis)

def row_gradient_rank(points,k):
    # Independently differentiate the exponent list. Low-pivot row elimination.
    exponents = list(combinations_with_replacement(range(k),3))
    pivots = {}
    for p in points:
        derivs = [0]*k
        for j,(a,b,c) in enumerate(exponents):
            pa,pb,pc = ((p>>v)&1 for v in (a,b,c))
            if pb and pc: derivs[a] ^= 1<<j
            if pa and pc: derivs[b] ^= 1<<j
            if pa and pb: derivs[c] ^= 1<<j
        for row in derivs:
            while row:
                bit = row & -row
                if bit not in pivots:
                    pivots[bit] = row
                    break
                row ^= pivots[bit]
    return len(pivots)

def packable(labels, wdim, wanted):
    n = len(labels)
    masks = [sum(1<<j for j in b) for b in combinations(range(n),wdim)
             if wdim==0 or (wdim==1 and labels[b[0]]!=0) or
             (wdim==2 and len({labels[b[0]],labels[b[1]],0})==3)]
    @lru_cache(None)
    def can(free, left):
        return left==0 or any(free&m==m and can(free^m,left-1) for m in masks)
    return can((1<<n)-1,wanted)

def core_checks():
    n = 12
    planes = [(1,0),(3,1),(5,1),(9,1),(15,2)]
    cases = proper = avoid = 0
    for a in range(n+1):
        for b in range(n+1-a):
            check = [1]*a+[2]*b+[3]*(n-a-b)
            def score(w,dim):
                return 2*sum((w>>x)&1 for x in check)-9*dim
            W,dim = max(planes,key=lambda pair: score(*pair))
            core = [i for i,x in enumerate(check) if W&(1<<x)]
            outside = [i for i in range(n) if i not in core]
            assert 2*len(outside) <= 9*(2-dim)
            for target in core:
                assert packable([check[i] for i in core if i!=target],dim,4)
                avoid += 1
            p,k = enumeration_generator(check)
            y,l = systematic_generator(check)
            assert k==l
            combined = (column_gradient_rank(p,k),column_gradient_rank([p[i] for i in outside],k))
            separate = (row_gradient_rank(y,k),row_gradient_rank([y[i] for i in outside],k))
            assert combined == separate and combined[0]-combined[1] == k*len(core)
            proper += bool(outside)
            cases += 1
    print(f"Rank-two ambient checks, length 12: {cases} multisets, {proper} proper cores, "
          f"{avoid} single-deletion packings. Two ordinary cubic gradient ranks agree for each full set and complement.")

def fourier_checks():
    # Four iid nonzero columns in F_2^2. Exhaust every two-row subgenerator.
    n = 4
    field = range(1,4)
    matrices = list(product(field, repeat=n))
    counts = [[0]*16 for _ in range(16)]
    mass64 = [[0]*16 for _ in range(16)]
    for check in matrices:
        kernel = [c for c in range(16) if parity(c,check)==0]
        for a,b in product(kernel, repeat=2):
            counts[a][b] += 1
            mass64[a][b] += 64//len(kernel)**2
    for a,b in product(range(16),repeat=2):
        cols = [((a>>i)&1) | (((b>>i)&1)<<1) for i in range(n)]
        fourier = 0
        for x,y in product(range(4),repeat=2):
            args = [(x if p&1 else 0) ^ (y if p&2 else 0) for p in cols]
            fourier += prod(3 if z==0 else -1 for z in args)
        assert fourier == 16*counts[a][b]
        w = min(weight(a),weight(b),weight(a^b))
        # Equivalent to point mass <= 2^-8 (1+15*(1/3)^w).
        assert 256*mass64[a][b]*3**w <= 64*len(matrices)*(3**w+15)
    assert sum(map(sum,mass64)) == 64*len(matrices)
    print("Two-row subcode law: 81 check draws and 256 row pairs, direct parity counts agree with Fourier inversion.")

def buffer_checks():
    n, s, r = 12, 3, 2
    b = n//s
    # Every labeled two-dimensional nonzero-column multiset up to permutation of labels.
    tested = 0
    for a in range(n+1):
        for c in range(n+1-a):
            labels = [1]*a + [2]*c + [3]*(n-a-c)
            frequencies = (a,c,n-a-c)
            def census(j):
                total = 0
                for T in combinations(range(n),j):
                    if not T:
                        total += r
                    elif all(labels[i]==labels[T[0]] for i in T):
                        total += 1
                return Fraction(total,comb(n,j))
            f = [census(j) for j in range(n+1)]
            # Independent hyperplane count: for j>0 defect is exactly the indicator of a constant block.
            assert f == [Fraction(2)]+[Fraction(sum(comb(v,j) for v in frequencies),comb(n,j))
                                       for j in range(1,n+1)]
            delta = [f[i]-f[i+1] for i in range(n)]
            assert all(left>=right for left,right in zip(delta,delta[1:]))
            hits = 0
            for J in combinations(range(n),b):
                for i,x in enumerate(labels):
                    span = {0}
                    for j in J:
                        if j!=i:
                            span |= {z^labels[j] for z in span}
                    hits += x not in span
            marginal = Fraction(hits,n*comb(n,b))
            assert marginal == Fraction(b,n)*delta[b-1]+Fraction(n-b,n)*delta[b]
            assert s*n*marginal <= Fraction(n*s,b-r)*f[r]
            tested += 1
    print(f"Spare-column proof: direct spans and hyperplane counts agree for all {tested} length-12 multisets.")

if __name__ == "__main__":
    cube_checks()
    core_checks()
    fourier_checks()
    buffer_checks()
