#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
namespace {
using Bits=unsigned;
constexpr Bits b(int i){return 1u<<i;}
constexpr int pc(Bits m){return std::popcount(m);}
constexpr Bits U=15,X=23,Y=43;
constexpr std::array<Bits,6> slots={X^b(0),X^b(1),X^b(2),Y^b(0),Y^b(1),Y^b(3)};
bool touch(Bits a,Bits b){return pc(a&b)>=3;}
struct Rule {int x,y;Bits left,right;};
using M=std::array<Bits,6>;
std::array<uint64_t,7> shapes{},cases{},cycles{};
int width=4; bool weak=false;
M V{},B{},same{},options{};
int room[6],n;
std::vector<Rule> pairs;
bool check_order(Bits alive,const M& lost){
    while(alive){
        Bits ok=0;
        for(int i=0;i<n;++i)if((alive&b(i)) && room[i]>pc(same[i]&alive)+pc(lost[i]))ok|=b(i);
        if(!ok)return false;
        alive^=ok;
    }
    return true;
}
bool assign_rule(int k,M lost){
    if(k==(int)pairs.size())return check_order(b(n)-1,lost);
    auto [i,j,a,c]=pairs[k];
    if((a&~lost[i])==0||(c&~lost[j])==0)return assign_rule(k+1,lost);
    if(pc(lost[i]|a)<room[i]){
        M t=lost;t[i]|=a;
        if(assign_rule(k+1,t))return true;
    }
    if(pc(lost[j]|c)<room[j]){
        lost[j]|=c;
        if(assign_rule(k+1,lost))return true;
    }
    return false;
}
bool greedy(){
    Bits rem=b(n)-1;
    while(rem){
        M forbid{};
        for(auto [i,j,a,c]:pairs)if((rem&b(i))&&(rem&b(j))){
            forbid[i]|=a;forbid[j]|=c;
        }
        Bits ok=0;
        for(int i=0;i<n;++i)if((rem&b(i)) && room[i]>pc(rem&same[i])+pc(forbid[i]))ok|=b(i);
        if(!ok)return false;
        rem^=ok;
    }
    return true;
}
void evaluate(int N){
    cases[n]++;pairs.clear();
    for(int i=0;i<n;++i){
        same[i]=options[i]=0;room[i]=width;
        for(int p=0;p<N;++p){
            if(V[i]&b(p))continue;
            Bits alt=B[i]|b(p);
            if(touch(U,alt))continue;
            bool priv=true;
            for(int j=0;j<n;++j)if(i!=j && touch(alt,V[j]))priv=false;
            if(!priv)continue;
            if(touch(alt,X)||touch(alt,Y))--room[i];
            else options[i]|=b(p);
        }
        for(int j=0;j<i;++j){
            int d=pc(B[i]&B[j]);
            if(d==2){
                same[i]|=b(j);same[j]|=b(i);
            } else if(d==1){
                Bits a=options[i]&B[j],c=options[j]&B[i];
                if(a&&c)pairs.push_back({i,j,a,c});
            } else if(d!=0)throw std::runtime_error("bad bases");
        }
    }
    if(greedy())return;
    cycles[n]++;
    if(weak||!assign_rule(0,M{}))throw std::runtime_error("unverified local case");
}
void select_bases(int i,int N){
    if(i==n){evaluate(N);return;}
    Bits possible=V[i];
    if(touch(X,V[i]))possible&=X;
    if(touch(Y,V[i]))possible&=Y;
    for(Bits p=possible;p;p&=p-1){
        Bits spike=p&-p;
        B[i]=V[i]^spike;
        select_bases(i+1,N);
    }
}
void select_rows(int k,int N){
    if(k==6){
        shapes[n]++;
        select_bases(0,N);return;
    }
    Bits f=slots[k];
    for(int i=0;i<n;++i)if((V[i]&f)==f){
        select_rows(k+1,N);return;
    }
    select_rows(k+1,N);
    for(int p=4;p<=N;++p){
        Bits v=f|b(p);
        if(pc(v)!=4 || v==X || v==Y || touch(v,U))continue;
        bool good=true;
        for(int i=0;i<n;++i)if(touch(v,V[i]))good=false;
        for(int i=0;i<k;++i)if((slots[i]&v)==slots[i])good=false;
        if(!good)continue;
        V[n++]=v;
        select_rows(k+1,N+(p==N));--n;
    }
}
}
int main(int argc,char**argv){
    if(argc>1)width=std::stoi(argv[1]);
    if(argc>2)weak=true;
    try{select_rows(0,6);}
    catch(std::exception &e){std::cout<<e.what()<<'\n';return 2;}
    uint64_t a=0,c=0,d=0;
    for(int i=0;i<=6;++i){
        a+=shapes[i];c+=cases[i];d+=cycles[i];
        std::cout<<i<<" "<<shapes[i]<<" "<<cases[i]<<" "<<cycles[i]<<"\n";
    }
    std::cout<<"total "<<a<<" "<<c<<" "<<d<<"\n";
}
