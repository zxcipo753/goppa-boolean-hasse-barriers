#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <map>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using U=std::uint32_t;
using Word=std::uint64_t;
using Points=std::vector<U>;

int small_rank(const Points& values) {
    std::array<U,32> pivot{};
    int dimension=0;
    for(U v:values) while(v) {
        auto j=std::bit_width(v)-1;
        if(!pivot[j]) {pivot[j]=v; ++dimension; break;}
        v^=pivot[j];
    }
    return dimension;
}
Points masks(int k,int d) {
    Points result;
    for(U x=0;x<(1u<<k);++x) if(std::popcount(x)==d) result.push_back(x);
    return result;
}
struct PackedRank {
    using Row=std::array<Word,47>;
    std::vector<Row> piv;
    int width,rank=0;
    explicit PackedRank(unsigned n):piv(n),width((n+63)/64) {
        if(width>47) throw std::logic_error("fixture width");
    }
    void add(Row row) {
        for(int w=width-1;w>=0;--w) while(row[w]) {
            unsigned i=w*64+std::bit_width(row[w])-1;
            if(piv[i][w]==0) {piv[i]=row; ++rank; return;}
            for(int j=0;j<=w;++j) row[j]^=piv[i][j];
        }
    }
};
int jets(int k,int d,const Points& points) {
    auto terms=masks(k,d);
    PackedRank span(terms.size());
    Points deriv;
    for(int j=0;j<d-1;++j) {
        auto layer=masks(k,j);
        deriv.insert(deriv.end(),layer.begin(),layer.end());
    }
    for(U p:points) {
        if(std::popcount(p)<2) continue; // every degree-d squarefree term has order >=d-1
        for(U s:deriv) {
            PackedRank::Row row{};
            for(unsigned i=0;i<terms.size();++i) {
                U a=terms[i];
                if((a&s)==s && !(a&~(p|s))) row[i/64]|=Word(1)<<(i%64);
            }
            span.add(row);
        }
    }
    return span.rank;
}
int distance(const Points& points,int k) {
    int minimum=points.size();
    for(U m=1;m<(1u<<k);++m) {
        int weight=0;
        for(U p:points) weight+=std::popcount(p&m)%2;
        minimum=std::min(minimum,weight);
    }
    return minimum;
}

void determinant(std::ostream& out) {
    Points edges;
    for(int j=0;j<5;++j) edges.push_back(1u<<j);
    for(int i=0;i<5;++i) for(int j=i+1;j<5;++j) edges.push_back((1u<<i)|(1u<<j));
    Points train;
    for(U a=1;a<32;++a) {
        U z=a;
        for(unsigned j=5;j<edges.size();++j) if((a&edges[j])==edges[j])
            z^=edges[j]|(1u<<j);
        train.push_back(z);
    }
    std::vector<int> value(1u<<15);
    int terms=0;
    for(U m:masks(15,5)) {
        Points selected;
        for(unsigned j=0;j<15;++j) if(m&(1u<<j)) selected.push_back(edges[j]);
        if(small_rank(selected)==5) {value[m]=1; ++terms;}
    }
    for(int i=0;i<15;++i) for(U m=0;m<value.size();++m)
        if(m&(1u<<i)) value[m]^=value[m^(1u<<i)];
    std::vector<bool> covered(1u<<15);
    for(U center:train) for(U e=0;e<value.size();++e) if(std::popcount(e)<4) {
        if(value[e^center]) throw std::logic_error("nonzero training ball");
        covered[e^center]=true;
    }
    auto all=train;
    all.push_back(31); // diagonal entries of I_5
    int train_rank=jets(15,5,train);
    out<<"n\tk\td\tu\tdistance\tmonomials\tball_union\theld_value\ttrain_rank\tkernel\n";
    out<<32<<'\t'<<15<<'\t'<<5<<'\t'<<4<<'\t'<<distance(all,15)<<'\t'<<terms<<'\t'
       <<std::count(covered.begin(),covered.end(),true)<<'\t'<<value[31]<<'\t'<<train_rank<<'\t'<<3003-train_rank<<'\n';
}

struct TinyUniform {
    std::array<std::array<unsigned,16>,2> row_space{},eval{};
    std::map<std::tuple<int,int,int>,unsigned> hist;
    static unsigned extend(unsigned span,unsigned v) {
        if(span&(1u<<v)) return span;
        unsigned ans=span;
        for(unsigned i=0;i<16;++i) if(span&(1u<<i)) ans|=1u<<(i^v);
        return ans;
    }
    TinyUniform() {
        for(int d:{3,4}) {
            auto terms=masks(4,d);
            for(U p=0;p<16;++p) {
                U local=1;
                for(U s=0;s<16;++s) if(std::popcount(s)<d-1) {
                    U row=0;
                    for(unsigned j=0;j<terms.size();++j)
                        if((s&terms[j])==s && !(terms[j]&~(p|s))) row|=1u<<j;
                    if(!s) eval[d-3][p]=row;
                    local=extend(local,row);
                }
                row_space[d-3][p]=local;
            }
        }
    }
    void enumerate(Points& p,int dimension) {
        if(p.size()==7) {
            if(dimension==3) {
                p.push_back(8);
                int delta=distance(p,4);
                for(int d:{3,4}) ++hist[{d,delta,-1}];
                p.pop_back();
            } else if(dimension==4) {
                std::array<unsigned,2> trained{1,1};
                for(unsigned i=0;i<2;++i) for(auto x:p) {
                    unsigned local=row_space[i][x];
                    for(unsigned j=1;j<16;++j) if(local&(1u<<j)) trained[i]=extend(trained[i],j);
                }
                for(U held=0;held<16;++held) {
                    p.push_back(held);
                    int delta=distance(p,4);
                    for(int d:{3,4}) ++hist[{d,delta,!(trained[d-3]&(1u<<eval[d-3][held]))}];
                    p.pop_back();
                }
            }
            return;
        }
        if(dimension+int(8-p.size())<4) return;
        for(U x=0;x<(1u<<dimension);++x) {
            p.push_back(x); enumerate(p,dimension); p.pop_back();
        }
        if(dimension<4) {p.push_back(1u<<dimension); enumerate(p,dimension+1); p.pop_back();}
    }
};

void higher(std::ostream& out) {
    out<<"k\td\tp\tq\trank_p\trank_q\tjoint_rank\n";
    for(U q:{121u,59u}) for(int d:{3,4})
        out<<7<<'\t'<<d<<'\t'<<7<<'\t'<<q<<'\t'<<jets(7,d,{7})<<'\t'<<jets(7,d,{q})<<'\t'<<jets(7,d,{7,q})<<'\n';
    for(int k:{6,7,8,9}) for(int a=2;a<k-1;++a) for(int b=2;a+b<=k;++b) {
        U p=(1u<<a)-1, q=((1u<<b)-1)<<a;
        for(int d=2;d<=std::min(k,6);++d)
            out<<k<<'\t'<<d<<'\t'<<p<<'\t'<<q<<'\t'<<jets(k,d,{p})<<'\t'<<jets(k,d,{q})<<'\t'<<jets(k,d,{p,q})<<'\n';
    }
}

void disjoint_blocks(std::ostream& out) {
    out << "k\td\tsupport_masks\tjoint_rank\n";
    const std::vector<std::pair<int, Points>> cases = {
        {6, {3, 12, 48}}, {7, {1, 2, 4, 8}}, {8, {3, 12, 48, 192}},
        {9, {1, 6, 56, 448}}, {10, {7, 56, 192}}
    };
    for (const auto& [k, points] : cases) {
        std::string labels;
        for (auto p : points) {
            if (!labels.empty()) labels += ",";
            labels += std::to_string(p);
        }
        for (int d = 2; d <= k; ++d)
            out << k << '\t' << d << '\t' << labels << '\t' << jets(k, d, points) << '\n';
    }
}

int main(int argc,char** argv) {
    if(argc!=2) return 2;
    std::string dir=argv[1];
    std::ofstream cert(dir+"/determinant.tsv"), quartic(dir+"/higher.tsv"), random(dir+"/uniform.tsv");
    std::ofstream disjoint(dir+"/disjoint.tsv");
    if(!cert||!quartic||!random||!disjoint) return 2;
    determinant(cert); higher(quartic);
    disjoint_blocks(disjoint);
    TinyUniform census;
    Points points;
    census.enumerate(points,0);
    random<<"d\tdistance\tscalar_dimension\tcodes\n";
    for(auto [key,count]:census.hist) {
        auto [d,dist,gain]=key;
        random<<d<<'\t'<<dist<<'\t'<<gain<<'\t'<<count<<'\n';
    }
}
