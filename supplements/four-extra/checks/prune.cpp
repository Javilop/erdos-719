// Independent elimination of possible largest exterior packings.
#include <sstream>
#include "sets.hpp"
bool relaxed=false;
template <class Fun> void select_k(int u,int k,int f,Fun visit){
    if(k==0){visit(f);return;}
    while(u){
        int x=u&-u;u^=x;
        select_k(u,k-1,f+x,visit);
    }
}
Rows parse(const string& line){
    istringstream input(line);
    Rows W;
    for(string s;input>>s;){
        int f=0;
        for(char x:s){
            if(!((x>='0'&&x<='9')||(x>='A'&&x<='F')))throw invalid_argument("non-hexadecimal name");
            int a=(x>='A' ? x-'A'+10 : x-'0');
            f|=1<<a;
        }
        if(s.size()!=4||bits(f)!=4)throw invalid_argument("bad row");
        W.push_back(f);
    }
    return W;
}
struct Record{
    Rows packing;
    vector<pair<int,int>> choices;
    vector<int> candidates;
    bool alive=true;
    explicit Record(Rows w):packing(move(w)){}
};
struct Lists{
    map<Key,int> exact;
    set<Key> fast;
    vector<Record> states;
    void read(int m){
        ifstream input("build/W"+to_string(m));
        if(!input)throw invalid_argument("missing input");
        for(string l;getline(input,l);){
            auto W=parse(l);
            const int U=points(W);
            assert(U==(1<<bits(U))-1 && bits(U)<=16 && int(W.size())==m);
            for(int i=0;i<m;++i)for(int j=0;j<i;++j)assert(bits(W[i]&W[j])<=2);
            if(!exact.emplace(canonical(W),states.size()).second)throw invalid_argument("duplicate");
            fast.insert(signature(W));
            states.emplace_back(move(W));
        }
        if(input.bad()||states.empty())throw runtime_error("unreadable list");
    }
} lists[10];
void make_choices(Record& state){
    // One placeholder X. Exterior rows cannot involve two new points.
    auto&W=state.packing;
    const int U=points(W),X=U+1,w=W.size();
    set<int> universe;
    for(int f:W)each(f,[&](int a){
        int t=f^a;
        each((U|X)^t,[&](int v){universe.insert(t+v);});
    });
    // If a substitution gives a packing of the same size, store
    // the index of its new class. Otherwise keep the candidate
    // unconditionally (-1).
    for(int r:universe){
        Rows V{r};
        for(int f:W)if(bits(f&r)<=2)V.push_back(f);
        int k=V.size();
        if(k>w)throw runtime_error("free row");
        if(k==w&&!lists[k].fast.count(signature(V)))continue;
        int target=-1;
        if(k==w){
            auto it=lists[k].exact.find(canonical(V));
            if(it==lists[k].exact.end())continue;
            target=it->second;
        }
        state.choices.emplace_back(r,target);
    }
}
vector<int> tips(1<<17);
void supports(Record& state,const Lists& data,bool first){
    auto&W=state.packing;
    int U=points(W),X=U+1;
    for(auto [r,t]:state.choices)if(t<0||data.states[t].alive)
        each(r,[&](int x){tips[r^x]|=x;});
    auto eligible=[&](int Q){
        int absent=0;
        for(int a=Q;a;a&=a-1)for(int b=a&(a-1);b;b&=b-1){
            int edge=(a&-a)+(b&-b);
            if(!(tips[Q^edge]&~Q)){
                if(absent&edge)return false;
                absent|=edge;
            }
        }
        return true;
    };
    // Candidate lists can only shrink. All classes in one round
    // are tested against the same snapshot of the preceding round.
    if(first){
        select_k(U|X,5,0,[&](int Q){
            int h=0;
            for(int f:W){
                if((f&Q)==f)return;
                h+=bits(f&Q)>=2;
            }
            if((relaxed||h>=3)&&eligible(Q))state.candidates.push_back(Q);
        });
    }else{
        auto& C=state.candidates;
        C.erase(remove_if(C.begin(),C.end(),[&](int Q){return !eligible(Q);}),C.end());
    }
    for(auto [r,t]:state.choices)each(r,[&](int x){tips[r^x]=0;});
}
constexpr int limit=20;
bool possible(const Record& state){
    const auto& C=state.candidates;
    auto&W=state.packing;
    if(int(C.size())<limit)return false;
    int U=points(W);
    // Reuse the zeroed buffer to count triples of old points.
    int n=0,a0=0;
    for(int Q:C){
        if(Q&~U)++a0;
        select_k(Q&U,3,0,[&](int t){if(tips[t]++==0)++n;});
    }
    for(int Q:C)select_k(Q&U,3,0,[&](int t){tips[t]=0;});
    return n>=4*limit && n+6*a0>=10*limit;
}
int main(int argc,char** argv){
    if(argc>1){
        if(argc!=2||string(argv[1])!="--relaxed")return 2;
        relaxed=true;
    }
    for(int m=3;m<=8;++m){
        if(relaxed&&m!=5)continue;
        lists[m].read(m);
        auto& data=lists[m];
        for(auto& s:data.states)make_choices(s);
        cout<<m<<" rows, "<<data.states.size()<<" states"<<endl;
        for(int pass=1;;++pass){
            int before=0,maximum=0;
            Rows dead;
            for(size_t j=0;j<data.states.size();++j){
                auto& s=data.states[j];if(!s.alive)continue;
                ++before;
                supports(s,data,pass==1);
                maximum=max(maximum,int(s.candidates.size()));
                if(!possible(s))dead.push_back(j);
            }
            cout<<"round "<<pass<<" start "<<before<<" removed "<<dead.size()<<" max "<<maximum<<endl;
            if(dead.empty())break;
            for(int j:dead)data.states[j].alive=false;
            if(before==int(dead.size()))break;
        }
        int count=0;
        for(auto& s:data.states)count+=s.alive;
        cout<<"left "<<count<<endl;
        if(!relaxed&&count)return 1;
        if(relaxed&&!count)return 1;
    }
    return 0;
}
