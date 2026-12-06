#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using U=std::uint32_t;
using Mass=std::uint64_t;
using Poly=std::array<int,7>;

struct Field {
    int log[32]{}, exp[62]{}, mult[32][32]{};
    U column[32][32]{};
    Field() {
        int x=1;
        for(int i=0;i<31;++i) {
            exp[i]=exp[i+31]=x; log[x]=i;
            x<<=1;
            if(x&32) x^=41; // reciprocal irreducible X^5+X^3+1
        }
        if(x!=1) throw std::logic_error("primitive polynomial");
        for(int a=1;a<32;++a) for(int b=1;b<32;++b) mult[a][b]=exp[log[a]+log[b]];
        for(int a=0;a<32;++a) for(int v=1;v<32;++v) {
            int term=v;
            for(int j=0;j<6;++j) {
                column[a][v]|=U(term)<<(5*j);
                term=mult[a][term];
            }
        }
    }
    std::pair<int,int> rank_and_coloops(const Poly& g) const {
        std::array<U,30> rows{};
        for(int a=0;a<32;++a) {
            int value=1;
            for(int i=5;i>=0;--i) value=mult[value][a]^g[i];
            if(!value) throw std::logic_error("reducible polynomial escaped sieve");
            U col=column[a][exp[31-log[value]]];
            while(col) {
                unsigned j=std::countr_zero(col);
                rows[j]|=1u<<a;
                col&=col-1;
            }
        }
        int r=0;
        for(int j=0;j<32 && r<30;++j) {
            int i=r;
            while(i<30 && !(rows[i]&(1u<<j))) ++i;
            if(i==30) continue;
            std::swap(rows[r],rows[i]);
            for(int k=0;k<30;++k) if(k!=r && (rows[k]&(1u<<j))) rows[k]^=rows[r];
            ++r;
        }
        int coloops=0;
        for(int i=0;i<r;++i) if(std::has_single_bit(rows[i])) ++coloops;
        return {r,coloops};
    }
};

struct Family {
    const Field& f;
    Poly pattern; // -1 for an unrestricted coefficient
    std::vector<bool> reducible;
    std::vector<int> free;
    Family(const Field& field,Poly p):f(field),pattern(p) {
        for(int i=0;i<6;++i) if(p[i]<0) free.push_back(i);
        reducible.resize(1u<<(5*free.size()));
    }
    void multiples(int e,const Poly& divisor,int j,Poly& other) {
        if(j<0) {
            Poly product{};
            for(int a=0;a<=e;++a) for(int b=0;b<=6-e;++b)
                product[a+b]^=f.mult[divisor[a]][other[b]];
            for(int i=0;i<e;++i) if(pattern[i]>=0 && product[i]!=pattern[i]) return;
            U index=0;
            for(unsigned l=0;l<free.size();++l) index|=U(product[free[l]])<<(5*l);
            reducible[index]=true;
            return;
        }
        if(pattern[e+j]<0) {
            for(int c=0;c<32;++c) {other[j]=c; multiples(e,divisor,j-1,other);}
        } else {
            int c=pattern[e+j];
            for(int a=0;a<e;++a) if(e+j-a<=6-e) c^=f.mult[divisor[a]][other[e+j-a]];
            other[j]=c; multiples(e,divisor,j-1,other);
        }
    }
    void count(Mass multiplicity,std::array<Mass,31>& full,std::array<Mass,31>& deletions) {
        for(int e=1;e<=3;++e) for(U lower=0;lower<(1u<<(5*e));++lower) {
            Poly divisor{},other{};
            divisor[e]=other[6-e]=1;
            for(int j=0;j<e;++j) divisor[j]=(lower>>(5*j))&31;
            multiples(e,divisor,5-e,other);
        }
        for(U index=0;index<reducible.size();++index) {
            if(reducible[index]) continue;
            Poly g=pattern;
            for(unsigned l=0;l<free.size();++l) g[free[l]]=(index>>(5*l))&31;
            auto [r,c]=f.rank_and_coloops(g);
            full[r]+=multiplicity;
            deletions[r]+=multiplicity*(32-c);
            if(c) deletions[r-1]+=multiplicity*c;
        }
    }
};

int main() {
    Field f;
    std::array<Mass,31> full{},deleted{};
    for(int trace_class : {0,1}) {
        Family group(f,{-1,-1,-1,-1,trace_class,1,1});
        group.count(31*16,full,deleted);
    }
    Family nonzero_cubic(f,{-1,-1,-1,1,0,0,1});
    nonzero_cubic.count(31*32,full,deleted);
    Family zero_cubic(f,{-1,1,-1,0,0,0,1});
    zero_cubic.count(31*32,full,deleted);
    std::cout<<"L\trank\tirreducibles\n";
    for(int L:{31,32}) for(int r=0;r<=30;++r) {
        Mass v=L==32?full[r]:deleted[r];
        if(L==31) {
            if(v%32) throw std::logic_error("translation sum");
            v/=32;
        }
        if(v) std::cout<<L<<'\t'<<r<<'\t'<<v<<'\n';
    }
}
