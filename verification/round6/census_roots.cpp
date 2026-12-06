#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>

using W=std::uint32_t;
using Count=std::uint64_t;
struct Tower {
    W small[32][32]{}, inv[32]{}, packed[32][1024]{}, frob[6][32]{};
    Tower() {
        for(W a=0;a<32;++a) for(W b=0;b<32;++b) {
            W x=a,y=b,v=0;
            while(y) {
                if(y&1) v^=x;
                y>>=1; x<<=1;
                if(x&32) x^=37; // X^5+X^2+1
            }
            small[a][b]=v;
            if(v==1) inv[a]=b;
        }
        for(W a=0;a<32;++a) for(W i=0;i<1024;++i)
            packed[a][i]=small[a][i&31] | (small[a][i>>5]<<5);
        for(int j=0;j<6;++j) {
            W e=1u<<(5*j);
            for(int s=0;s<5;++s) e=mul(e,e);
            for(W a=0;a<32;++a) frob[j][a]=scale(e,a);
        }
    }
    W scale(W x,W a) const {
        return packed[a][x&1023] | (packed[a][(x>>10)&1023]<<10) | (packed[a][x>>20]<<20);
    }
    W times_z(W x) const {
        W carry=x>>25;
        return ((x<<5)&((1u<<30)-1)) ^ carry ^ (carry<<5); // Z^6=Z+1
    }
    W mul(W x,W y) const {
        W acc=0;
        for(int j=5;j>=0;--j) acc=times_z(acc)^scale(y,(x>>(5*j))&31);
        return acc;
    }
    W inverse(W x) const {
        if(!x) throw std::logic_error("zero inverse");
        W v=1, base=x;
        for(W n=(1u<<30)-2;n;n>>=1) {
            if(n&1) v=mul(v,base);
            base=mul(base,base);
        }
        if(mul(x,v)!=1) throw std::logic_error("tower not a field");
        return v;
    }
    W conjugate(W x) const {
        W result=0;
        for(int j=0;j<6;++j) result^=frob[j][(x>>(5*j))&31];
        return result;
    }
    W affine_normal(W x) const {
        x&=~31u;
        if(!x) return 0;
        unsigned top=(std::bit_width(x)-1)/5;
        return scale(x,inv[x>>(5*top)]);
    }
    std::pair<unsigned,unsigned> rank_and_coloops(W alpha) const {
        // One inversion for all 32 reciprocals, using prefix products.
        std::array<W,32> prefix{};
        W product=1;
        for(W a=0;a<32;++a) { prefix[a]=product; product=mul(product,alpha^a); }
        W suffix=inverse(product);
        std::array<W,30> piv{}, labels{};
        W relation_support=0;
        unsigned rank=0;
        for(int a=31;a>=0;--a) {
            W x=mul(suffix,prefix[a]), label=1u<<a;
            suffix=mul(suffix,alpha^W(a));
            while(x) {
                unsigned i=std::bit_width(x)-1;
                if(!piv[i]) {piv[i]=x; labels[i]=label; ++rank; break;}
                x^=piv[i]; label^=labels[i];
            }
            if(!x) relation_support|=label;
        }
        return {rank,32u-unsigned(std::popcount(relation_support))};
    }
};

int main() {
    Tower f;
    std::array<Count,31> full{},puncture{};
    for(int high=1;high<=5;++high) {
        for(W low=0;low<(1u<<(5*(high-1)));++low) {
            W a=(1u<<(5*high))|(low<<5), x=a;
            unsigned orbit=0,degree=0;
            bool minimal=true;
            for(unsigned j=1;j<=6;++j) {
                x=f.conjugate(x);
                W y=f.affine_normal(x);
                if(y<a) {minimal=false;break;}
                if(!orbit && y==a) orbit=j;
                if(x==a) {degree=j;break;}
            }
            if(!minimal || degree!=6) continue;
            if(!orbit) throw std::logic_error("orbit");
            auto [rank,coloops]=f.rank_and_coloops(a);
            Count mass=32*31*orbit;
            full[rank]+=mass;
            puncture[rank]+=mass*(32-coloops);
            if(coloops) puncture[rank-1]+=mass*coloops;
        }
    }
    std::cout<<"L\trank\tirreducibles\n";
    for(int L:{31,32}) for(unsigned r=0;r<=30;++r) {
        Count mass=L==31?puncture[r]:full[r], divisor=L==31?192:6;
        if(mass%divisor) throw std::logic_error("nonintegral orbit mass");
        if(mass) std::cout<<L<<'\t'<<r<<'\t'<<mass/divisor<<'\n';
    }
}
