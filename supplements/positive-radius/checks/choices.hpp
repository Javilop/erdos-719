#pragma once
#include "demands.hpp"

// A second derivation of the choice test. Positions are actual
// four-sets, and the test for compatibility counts their intersections.
namespace choices {
const Row X=row("0123");
Rows owners(int n) {
    Rows M;
    for(int i=0;i<n;++i)M.push_back(X^bit(i)^bit(i+4));
    return M;
}
Lists candidates(const Rows& M,int i,int count) {
    Row ambient=united(M)|X|row("89AB");
    Rows H;
    for(Row x:points(M[i]))for(Row y:points(ambient^M[i])) {
        Row q=M[i]^x^y;
        if(!touch(q,X) && is_private(q,i,M)) H.push_back(q);
    }
    Lists L;
    for(size_t a=0;a<H.size();++a) {
        if(count==1)L.push_back({H[a]});
        if(count<2)continue;
        for(size_t b=0;b<a;++b)if(touch(H[a],H[b])) {
            L.push_back({H[b],H[a]});
            if(count==2)continue;
            for(size_t c=0;c<b;++c)if(touch(H[a],H[c])&&touch(H[b],H[c]))
                L.push_back({H[c],H[b],H[a]});
        }
    }
    return L;
}
bool select(const Lists& L,size_t i,size_t skip,Rows& picked) {
    if(i==L.size())return true;
    if(i==skip)return select(L,i+1,skip,picked);
    for(Row q:L[i])if(compatible(q,picked)) {
        picked.push_back(q);
        bool ok=select(L,i+1,skip,picked);
        picked.pop_back();
        if(ok)return true;
    }
    return false;
}
bool minimal_failure(const Lists& L) {
    Rows v;
    if(select(L,0,L.size(),v))return false;
    for(size_t i=0;i<L.size();++i) if(!select(L,0,i,v))return false;
    return true;
}
Rows normal(const Lists& L) {
    size_t n=L.size();
    std::array<int,12> to;
    for(int i=0;i<12;++i)to[i]=i;
    Rows best;
    do {
        for(int i=0;i<4;++i)to[i+4]=to[i]+4;
        do {
            Lists T(n);
            for(size_t i=0;i<n;++i)for(Row q:L[i]) {
                Row x=0;
                for(Row p=q;p;p&=p-1)x|=bit(to[std::countr_zero(p)]);
                T[to[i]].push_back(x);
            }
            Rows code;
            for(auto& d:T) {
                std::sort(d.begin(),d.end());
                for(Row q:d)code.push_back(q);
                code.push_back(0);
            }
            if(best.empty()||code<best)best=code;
        }while(std::next_permutation(to.begin()+8,to.end()));
    }while(std::next_permutation(to.begin(),to.begin()+n));
    return best;
}
// Count the private lists admitted before the local positivity test.
// A lost private row is an extra private row touching X.
int exclude(const Rows& M,const Lists& L) {
    Row ambient=X|united(M);
    for(const Rows& A:L)ambient|=united(A);
    std::vector<std::pair<size_t,Row>> extras;
    for(size_t i=0;i<L.size();++i)if(L[i].size()>1) {
        size_t count=0;
        for(Row x:points(M[i]))for(Row y:points(ambient^M[i])) {
            Row z=M[i]^x^y;
            if(!is_private(z,i,M)||!touch(z,X))continue;
            bool ok=true;
            for(Row q:L[i])ok&=touch(q,z);
            if(ok) {extras.emplace_back(i,z);++count;}
        }
        check(count<=1,"multiple lost options");
    }
    for(Row mask=0;mask<bit(extras.size());++mask) {
        Lists P=L;
        for(size_t i=0;i<extras.size();++i)if(mask&bit(i))
            P[extras[i].first].push_back(extras[i].second);
        bool rejected=false;
        for(Row S=0;S<bit(M.size());++S) if(size(S)==3) {
            Rows A; Lists B;
            for(size_t i=0;i<M.size();++i)if(S&bit(i)) {
                A.push_back(M[i]);B.push_back(P[i]);
            }
            if(!possible(A,B)) {rejected=true;break;}
        }
        if(!rejected) {
            check(M.size()==3,"failure on four positions");
            demands::record(X,M,P);
        }
    }
    return int(bit(extras.size()));
}
void run() {
    for(auto [n,s]:std::vector<std::pair<int,int>>{{3,1},{4,1},{3,2},{4,2},{4,3}}) {
        Rows M=owners(n);
        std::vector<Lists> D;
        for(int i=0;i<n;++i)D.push_back(candidates(M,i,i<s?1:(s==1?2:n-1)));
        std::set<Rows> seen;
        Lists L;
        int total=0;
        auto visit=[&](auto&& self,int i)->void {
            if(i==n) {
                if(!minimal_failure(L))return;
                if(!seen.insert(normal(L)).second)return;
                check(s!=1,"one singleton did not suffice");
                total+=exclude(M,L);return;
            }
            for(const Rows& R:D[i]) {
                bool ok=true;
                if(i<s)for(auto& Q:L) if(touch(R[0],Q[0])) {ok=false;break;}
                if(!ok)continue;
                L.push_back(R);
                self(self,i+1);
                L.pop_back();
            }
        };
        visit(visit,0);
        int patterns=s==1?0:(n==3?4:(s==2?9:2));
        int full=s==1?0:(n==3?6:(s==2?13:3));
        check(seen.size()==size_t(patterns)&&total==full,"choice tally");
        std::cout<<"Choices "<<n<<" positions, "<<s<<" singletons, "
                 <<seen.size()<<" failures, "<<total<<" private lists\n";
    }
}
}
