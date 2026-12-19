#include "sets.hpp"
bool score(const Rows&W){
    int m=W.size();
    if(m<=4)return true;
    int U=points(W),X=U+1;
    // A blocked support contains at least two distinct packed labels.
    // These have union of order four or five. One added point suffices.
    set<int> A;
    vector<int> labels;
    for(int f:W)each(f,[&](int x){labels.push_back(f^x);});
    for(int f:labels)for(int g:labels)if(f<g){
        int q=f|g;
        if(bits(q)==5)A.insert(q);
        if(bits(q)==4)each((U|X)^q,[&](int x){A.insert(q|x);});
    }
    vector<int> q;
    for(int a:A){
        int remain=a;
        bool legal=true;
        for(int f:W){
            if((f&a)==f){legal=false;break;}
            if(bits(f&a)==3)remain&=f;
        }
        if(legal&&!remain)q.push_back(a);
    }
    int z=q.size();
    if(z<m-4)return false;
    vector<vector<int>> options;
    vector<int> demand;
    for(int s=1;s<(1<<m);++s){
        if(bits(s)<5)continue;
        vector<int> o;
        for(int i=0;i<z;++i){
            int remain=q[i];
            for(int j=0;j<m;++j)if((s>>j&1)&&bits(q[i]&W[j])==3)remain&=W[j];
            if(!remain)o.push_back(i);
        }
        if((int)o.size()<bits(s)-4)return false;
        options.push_back(o);
        demand.push_back(bits(s)-4);
    }
    // Status 0 unavailable, 1 available, 2 already selected.
    // The placeholder X can denote a different point at each support.
    function<bool(vector<int>)> search=[&](vector<int> state){
        int best=-1,slack=z+1;
        for(int j=0;j<(int)demand.size();++j){
            int need=demand[j],avail=0;
            for(int i:options[j]){
                need-=state[i]==2;
                avail+=state[i]==1;
            }
            if(need>avail)return false;
            if(need>0&&avail-need<slack){slack=avail-need;best=j;}
        }
        if(best<0)return true;
        for(int i:options[best])if(state[i]==1){
            auto next=state;
            next[i]=2;
            for(int j=0;j<z;++j)if(next[j]==1&&bits(q[i]&q[j]&U)>2)next[j]=0;
            if(search(next))return true;
            state[i]=0;
        }
        return false;
    };
    return search(vector<int>(z,1));
}
void output(ofstream&out,const Rows&W){
    const string names="0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";
    bool first=true;
    for(int f:W){
        if(!first)out<<' ';
        first=false;
        each(f,[&](int x){out<<names[__builtin_ctz((unsigned)x)];});
    }
    out<<'\n';
}
int main(){
    vector<Rows> old(1);
    for(int m=1;m<=9;++m){
        set<Key> previous,seen;
        for(auto &W:old)previous.insert(signature(W));
        vector<Rows> next;
        map<int,int> count;
        ofstream out("build/W"+to_string(m));
        out.exceptions(ios::badbit|ios::failbit);
        for(auto W:old){
            int U=points(W),n=bits(U);
            assert(n<=24 && U==(1<<n)-1);
            int filled=0;
            each(U,[&](int x){
                int d=0;
                for(int f:W)d+=bool(f&x);
                if(d==4)filled|=x;
            });
            auto add=[&](int r){
                for(int f:W)if(bits(f&r)>2)return;
                Rows V=W;
                V.push_back(r);
                // Only add a row of least profile. Every orbit has such a deletion.
                auto p=profile(V);
                if(p.back()!=*min_element(p.begin(),p.end()))return;
                if(m>=6)for(int i=0;i<m-1;++i){
                    Rows L=V;
                    L.erase(L.begin()+i);
                    if(!previous.count(signature(L)))return;
                }
                Key k=canonical(V);
                if(!seen.insert(k).second)return;
                if(!score(V))return;
                auto T=restore(k,m);
                for(int f:T){
                    assert(bits(f)==4);
                    for(int g:T)if(f!=g)assert(bits(f&g)<=2);
                }
                assert(signature(T)==signature(V));
                ++count[k.size()];
                next.push_back(T);
            };
            // Enumerate the old part. New points have consecutive fresh names.
            function<void(int,int,int)> subsets=[&](int mask,int left,int f){
                add(f|(((1<<left)-1)<<n));
                if(!left)return;
                while(mask){
                    int a=mask&-mask;mask-=a;
                    subsets(mask,left-1,f|a);
                }
            };
            subsets(U^filled,4,0);
        }
        sort(next.begin(),next.end());
        for(auto&W:next)output(out,W);
        cout<<m<<" rows: "<<next.size()<<" systems, by order";
        for(auto &i:count)cout<<' '<<i.first<<"="<<i.second;
        cout<<endl;
        old.swap(next);
    }
    assert(old.empty());
    return 0;
}
