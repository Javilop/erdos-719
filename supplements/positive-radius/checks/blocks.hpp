#pragma once
#include "tables.hpp"

namespace blocks {
bool covered(Row x,const Rows& payment) {
    for(Row p:payment) {
        check(size(p)==3,"payment is a triple");
        if((p&x)==p)return true;
    }
    return false;
}
bool affordable(Rows F,int budget) {
    if(F.empty())return true;
    if(!budget)return false;
    Row x=F.back();
    for(Row a:points(x)) {
        Row face=x^a;
        Rows rest;
        for(Row y:F)if((face&y)!=face)rest.push_back(y);
        if(affordable(rest,budget-1))return true;
    }
    return false;
}
using Demands=std::map<Row,Rows>;
void test(const std::string& tag,const Rows& F,int m,const Rows& payment,
          Demands demand={},const Lists& swaps={}) {
    check(residuals(F,m,true),"local privacy");
    Rows packs;
    Row support=united(F),used=0;
    for(Row mask=0;mask<bit(F.size());++mask) if(size(mask)==m) {
        Rows M,P;
        for(size_t i=0;i<F.size();++i) if(mask&bit(i))M.push_back(F[i]);
        if(!packing(M))continue;
        for(size_t i=0;i<M.size();++i) {
            for(Row f:F)if(is_private(f,i,M))P.push_back(f);
            check(P.size()==i+1,"local private list");
        }
        int edges=0;
        for(size_t i=0;i<P.size();++i)for(size_t j=0;j<i;++j)
            edges+=touch(P[i],P[j]);
        check(edges==m-1,"contact count");
        packs.push_back(mask);used|=mask;
    }
    check(used+1==bit(F.size()),"unused local row");
    std::set<Row> seen{packs.at(0)};
    for(size_t s=0;s<packs.size();++s)for(Row M:packs)for(Row N:packs)
        if(seen.contains(M)&&size(M&N)==m-1)seen.insert(N);
    check(seen.size()==packs.size(),"disconnected local choices");
    auto paid=[&](Row u) {
        check(covered(u,payment),"unpaid local obligation");
        for(const auto& alternative:swaps) {
            check(alternative.size()==payment.size(),"changed budget");
            check(covered(u,alternative),"unpaid after change");
        }
    };
    Demands actual;
    Row ambient=support|row("789A");
    check(size(ambient)==size(support)+4,"four extra symbols");
    for(Row u=ambient;u;u=(u-1)&ambient)if(size(u)==4) {
        if(std::find(F.begin(),F.end(),u)!=F.end()) {paid(u);continue;}
        Row owners=0;
        Rows faces;
        for(size_t i=0;i<F.size();++i)if(touch(u,F[i])) {
            owners|=bit(i);
            insert(faces,u&F[i]);
        }
        int minimum=m;
        for(Row mask:packs)minimum=std::min(minimum,size(mask&owners));
        if(minimum==0)continue;
        if(minimum>=2||faces.size()==1)paid(u);
        else if(faces.size()==2)actual[u]=sorted(faces);
    }
    for(auto& [x,D]:demand)D=sorted(D);
    check(actual==demand,"two-face blockers "+tag);
    if(tag=="A-K23") {
        for(auto& [x,D]:actual) {
            bool yes=false;
            for(const auto& alternative:swaps)yes|=covered(x,alternative);
            check(yes,"individual extra request");
        }
    }
    if(tag=="mixed")check(affordable(F,5)&&!affordable(F,4),"sharp local cost");
    std::cout<<"Block "<<tag<<": "<<packs.size()<<" packings, "<<actual.size()
             <<" two-face requests\n";
}
void run() {
    for(bool bipartite:{false,true}) {
        Rows graph=bipartite?Rows{row("02"),row("03"),row("04"),row("12"),row("13"),row("14")}:
                             Rows{row("01"),row("12"),row("23"),row("34"),row("40")};
        Rows B,A;
        for(Row edge:graph) {
            B.push_back(edge|row("56"));A.push_back(edge^row("012345"));
        }
        if(bipartite) {
            Demands D;
            Lists swaps;
            for(Row x:points(row("234"))) {
                D[x|row("015")]={x|row("05"),x|row("15")};
                swaps.push_back({x|row("05"),x|row("15"),row("2345")^x});
            }
            test("A-K23",A,2,{row("235"),row("245"),row("345")},D,swaps);
            D.clear();
            for(Row x:points(row("234"))) {
                Row e=row("234")^x;
                D[e|row("56")]={points(e)[0]|row("56"),points(e)[1]|row("56")};
            }
            test("B-K23",B,2,{row("056"),row("156")},D);
        }else {
            test("A-C5",A,2,{row("015"),row("345"),row("135")});
            Demands D;
            Lists covers;
            for(Row x:points(row("01234")))for(Row y:points(row("01234")))if(x<y) {
                Row e=x|y;
                if(std::find(graph.begin(),graph.end(),e)!=graph.end())continue;
                D[e|row("56")]={x|row("56"),y|row("56")};
                Rows cover;
                for(Row z:points(row("01234")^e))cover.push_back(z|row("56"));
                covers.push_back(cover);
            }
            test("B-C5",B,2,covers.at(0),D,covers);
        }
    }
    for(const Type& t:types)if(t.name=="mixed") {
        Rows F;
        check((F=exact_mixed(t)).size()==14,"mixed support");
        test("mixed",F,3,{row("034"),row("015"),row("024"),row("023"),row("016")});
    }
}
}
