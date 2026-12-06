#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Word = std::uint32_t;
using Poly = std::array<int, 5>;

struct Field {
    int m, q;
    int product[64][64]{}, inverse[64]{};
    explicit Field(int degree) : m(degree), q(1 << degree) {
        int modulus = m == 4 ? 19 : (m == 5 ? 37 : 67);
        for (int a=0; a<q; ++a) for (int b=0; b<q; ++b) {
            int x=a, y=b, v=0;
            while (y) {
                if (y & 1) v ^= x;
                x <<= 1;
                if (x & q) x ^= modulus;
                y >>= 1;
            }
            product[a][b]=v;
            if (v==1) inverse[a]=b;
        }
        for (int a=1; a<q; ++a) if (!inverse[a]) throw std::logic_error("base field");
    }
    Poly unpack(Word bits, int degree) const {
        Poly a{};
        a[degree]=1;
        for (int j=0;j<degree;++j) a[j]=(bits>>(m*j))&(q-1);
        return a;
    }
    void census(int t) const {
        const int r=m*t;
        std::vector<bool> reducible(1u<<r);
        for (int e=1;e<=t/2;++e) for (Word i=0;i<(1u<<(m*e));++i) {
            Poly f=unpack(i,e);
            for (Word j=0;j<(1u<<(m*(t-e)));++j) {
                Poly h=unpack(j,t-e);
                Word code=0;
                for (int a=0;a<=e;++a) for (int b=0;b<=t-e;++b)
                    if (a+b<t) code ^= Word(product[f[a]][h[b]])<<(m*(a+b));
                reducible[code]=true;
            }
        }
        std::uint64_t hist[65][25]{};
        std::array<std::array<Word,64>,64> columns{};
        for (int a=0;a<q;++a) for (int v=1;v<q;++v) {
            int z=v;
            for (int j=0;j<t;++j) {
                columns[a][v] |= Word(z)<<(m*j);
                z=product[a][z];
            }
        }
        for (Word code=0;code<reducible.size();++code) if (!reducible[code]) {
            const auto g=unpack(code,t);
            std::array<Word,24> basis{};
            int rank=0;
            for (int a=0;a<q;++a) {
                int value=1;
                for (int j=t;j-- >0;) value=product[value][a]^g[j];
                if (!value) throw std::logic_error("root of irreducible");
                Word v=columns[a][inverse[value]];
                while (v) {
                    int top=std::bit_width(v)-1;
                    if (!basis[top]) {basis[top]=v; ++rank; break;}
                    v^=basis[top];
                }
                int L=a+1;
                if (L>=r && (L==q || !((L-r)%2))) ++hist[L][rank];
            }
        }
        for (int L=r;L<=q;++L) for (int z=0;z<=r;++z) if (hist[L][z])
            std::cout<<q<<'\t'<<t<<'\t'<<L<<'\t'<<z<<'\t'<<hist[L][z]<<'\n';
    }
};
int main() {
    std::cout<<"q\tt\tL\trank\tirreducibles\n";
    for (int m : {4,5,6}) {
        Field f(m);
        for (int t : {2,3}) f.census(t);
        if (m<6) f.census(4);
    }
}
