#pragma once
#include "restore.hpp"
namespace cross {
bool central(const Type& t) {return t.name=="B-top" || t.name=="B-path";}
void run() {
    std::uint64_t tests=0,passed=0,ruled=0,gained=0,raw=0;
    for(const Type& a:types)if(central(a))
        for(const Type& b:types)if(central(b)) {
            Row D=united(a.M)|united(a.P)|row("9ABCD");
            Rows Q=points((united(b.M)|united(b.P))&~restore::X);
            std::array<Row,32> map{};
            for(Row r:points(row("36")))for(Row s:points(row("01"))) {
                map[0]=r;map[1]=row("36")^r;
                map[3]=s;map[6]=row("01")^s;
                auto rename=[&](Row old) {
                    Row u=0;
                    while(old) {
                        u|=map[std::countr_zero(old)];
                        old&=old-1;
                    }
                    return u;
                };
                auto go=[&](auto&& self,size_t i,Row unused)->void {
                    if(i<Q.size()) {
                        for(Row x:points(unused)) {
                            map[std::countr_zero(Q[i])]=x;
                            self(self,i+1,unused^x);
                        }
                        return;
                    }
                    ++tests;
                    Rows M=a.M,P=a.P;
                    for(Row m:b.M)M.push_back(rename(m));
                    for(Row p:b.P)P.push_back(rename(p));
                    if(!valid(M,P))return;
                    ++passed;
                    Rows F;
                    if(!force(M,P,F)) {++ruled;return;}
                    if(raw==0) {
                        Rows bare=M;bare.insert(bare.end(),P.begin(),P.end());
                        if(!restore::augment(bare,6))++raw;
                    }
                    check(restore::augment(F,6),"two-edge augmentation");
                    ++gained;
                };
                go(go,0,D&~restore::X);
            }
        }
    check(gained>0&&raw>0&&passed==gained+ruled,"cross controls");
    std::cout<<"Two edges: "<<tests<<" maps, "<<passed<<" valid, "
             <<ruled<<" locally excluded, "<<gained<<" augmented\n";
}
}
