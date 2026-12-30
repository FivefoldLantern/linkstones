#include <cstdint>
#include <string>
#include <array>
#include <algorithm>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <intrin.h>
using namespace std;
using U=uint32_t;
int first(U v) {unsigned long x;_BitScanForward(&x,v);return static_cast<int>(x);}
struct Board {
    int n=5;
    std::array<U,24> edges{};
    U init=0, active=0;
    void join(int a,int b){
        if(a<0||b<0)return;
        edges[a]|=1u<<b;
        edges[b]|=1u<<a;
    }
    explicit Board(string str){
        vector<int> ids;
        str.erase(remove(str.begin(),str.end(),'/'),str.end());
        int port=(int)str.size()-4;
        if(str=="-")port=0;
        else if(str[port]=='-')throw runtime_error("port");
        for(int i=0;i<(int)str.size();++i){
            int k=str[i]=='-'?-1:(i==port?0:n++);
            ids.push_back(k);
            if(i>=4)join(k,ids[i-4]);
            if(i%4)join(k,ids[i-1]);
            if(str[i]=='B')init|=1u<<k;
        }
        active=(1u<<n)-1;
        if(str=="-")active^=1;
    }
    void outside(U a,U tag){
        init |= tag<<1;
        for(int i=0;i<5;++i) for(int j=i+1;j<5;++j){
            if((a&1) && (active&(1u<<i)))join(i,j);
            a>>=1;
        }
    }
};
vector<unsigned> mark(1<<20);
unsigned epoch=0;
struct Solver {
    Board b;
    bool win(U filled,U offered){
        unsigned code=mark[filled];
        if((code>>1)==epoch)return code&1;
        // offered is determined by filled and the initial offers.
        bool ans=false;
        for(U pick=offered;pick;pick=(pick-1)&offered){
            U nxt=offered;
            for(U todo=pick;todo;todo&=todo-1)nxt|=b.edges[first(todo)];
            if(!win(filled|pick,nxt & ~(filled|pick))){ans=true;break;}
        }
        mark[filled]=epoch*2+ans;
        return ans;
    }
    bool calc(unsigned bits,unsigned tag){
        ++epoch;
        if(b.n>20)throw runtime_error("too many vertices");
        b.outside(bits,tag);
        return win(0,b.init);
    }
};
int main(){
    ifstream in("interfaces.txt");
    unsigned seen=0;
    for(string a,b;in>>a>>b;){
        ++seen;
        Board l(a),r(b);
        for(unsigned bits=0;bits<1024;++bits){
            for(unsigned tg=0;tg<16;++tg){
                bool u=Solver{l}.calc(bits,tg);
                bool v=Solver{r}.calc(bits,tg);
                if(u!=v){cerr<<"Mismatch "<<a<<" vs "<<b<<" bits="<<bits<<" b="<<tg<<endl;return 1;}
            }
        }
        cout<<seen<<" "<<a<<" -> "<<b<<" OK"<<endl;
    }
    if(seen!=18)throw runtime_error("missing input");
    cout<<"equal outcomes "<<epoch/2<<endl;
}
