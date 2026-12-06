#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using W=std::uint32_t;
using Row=std::uint64_t;

struct TowerFreeField {
    int bits;
    W size, order, modulus;
    std::vector<W> exp, log;
    W step(W a) const {
        W v=a<<1;
        return v&size ? v^modulus : v;
    }
    W multiply(W a, W b) const {
        W v=0;
        while (b) {if (b&1) v^=a; a=step(a); b>>=1;}
        return v;
    }
    W power(W a,W n) const {
        W v=1;
        while(n) {if(n&1) v=multiply(v,a); a=multiply(a,a); n>>=1;}
        return v;
    }
    explicit TowerFreeField(int r):bits(r),size(1u<<r),order(size-1),exp(order),log(size) {
        std::vector<W> factors;
        W n=order;
        for(W p=2;p*p<=n;++p) if(n%p==0) {
            factors.push_back(p);
            while(n%p==0) n/=p;
        }
        if(n>1) factors.push_back(n);
        for(modulus=size+1;modulus<2*size;modulus+=2) {
            if(power(2,order)!=1) continue;
            bool primitive=true;
            for(W p:factors) if(power(2,order/p)==1) primitive=false;
            if(primitive) break;
        }
        if(modulus>=2*size) throw std::logic_error("primitive element");
        W x=1;
        for(W j=0;j<order;++j) {exp[j]=x;log[x]=j;x=step(x);}
    }
    std::vector<W> baseLabels(int m) const {
        int q=1<<m, basePoly=m==4 ? 19 : (m==5 ? 37 : 67);
        W theta=0;
        for(int s=0;s<q-1;++s) {
            W x=exp[s*(order/(q-1))],v=1;
            for(int i=m;i-- >0;) v=multiply(v,x)^((basePoly>>i)&1);
            if(!v) {theta=x;break;}
        }
        if(!theta) throw std::logic_error("field embedding");
        std::vector<W> values{0};
        W b=1;
        for(int i=0;i<m;++i) {
            const int upto=values.size();
            for(int j=0;j<upto;++j) values.push_back(values[j]^b);
            b=multiply(b,theta);
        }
        return values;
    }
};
void run(int m,int t) {
    const int q=1<<m,r=m*t;
    TowerFreeField f(r);
    const auto labels=f.baseLabels(m);
    std::uint64_t hist[65][25]{};
    for(W e=0;e<f.order;++e) {
        W y=e;
        int degree=0;
        do {y=(std::uint64_t(y)*q)%f.order; ++degree;} while(y>e);
        if(y!=e || degree!=t) continue;
        const W beta=f.exp[e];
        std::array<Row,24> rows{};
        for(int j=0;j<q;++j) {
            W den=beta^labels[j];
            if(!den) throw std::logic_error("degree");
            W v=f.exp[(f.order-f.log[den])%f.order];
            while(v) {
                auto l=std::countr_zero(v);
                rows[l]|=Row(1)<<j;
                v&=v-1;
            }
        }
        std::array<Row,64> piv{};
        for(int i=0;i<r;++i) {
            Row v=rows[i];
            while(v) {
                auto j=std::countr_zero(v);
                if(!piv[j]) {piv[j]=v;break;}
                v^=piv[j];
            }
        }
        int rank=0;
        for(int L=1;L<=q;++L) {
            rank+=piv[L-1]!=0;
            if(L>=r && (L==q || !((L-r)%2))) ++hist[L][rank];
        }
    }
    for(int L=r;L<=q;++L) for(int z=0;z<=r;++z) if(hist[L][z])
        std::cout<<q<<'\t'<<t<<'\t'<<L<<'\t'<<z<<'\t'<<hist[L][z]<<'\n';
}
int main(){
    std::cout<<"q\tt\tL\trank\tirreducibles\n";
    for(int m:{4,5,6}){
        for(int t:{2,3}) run(m,t);
        if(m<6) run(m,4);
    }
}
