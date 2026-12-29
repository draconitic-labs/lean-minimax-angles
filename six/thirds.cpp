// Finite obstruction for three changes per half-turn, in units of pi/11.
// C++20. Assertions are part of the check.
#ifdef NDEBUG
#error Compile with assertions enabled
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <vector>

using namespace std;
using Bits = uint32_t;
using Count = uint64_t;
constexpr int T = 11, R = 2*T, W = 7;
constexpr Bits halfmask = (1u<<T)-1, full = (1u<<R)-1;
constexpr int size_goal = 21;
constexpr int pairs(int n) { return n*(n-1)/2; }
constexpr int E = pairs(size_goal);

constexpr Bits bit(int i) { return 1u<<i; }
int take(Bits &x) {
    assert(x);
    int i = countr_zero(x);
    x &= x-1;
    return i;
}
Bits turn(Bits x, int k) { return ((x>>k) | (x<<(R-k))) & full; }
Bits reverse_ray(Bits x) { return turn(x,T); }
Bits extend(int u) { return u | ((u^halfmask)<<T); }
Bits pos(Bits w) { return w & turn(w,1); }
Bits slots(Bits a, Bits b) { return pos(a) & reverse_ray(pos(b)); }

// In a directed triangle the three cyclic gaps are between 2 and 11.
// allowed[i][j] is the mask for the third directed side.
Bits allowed[R][R], normals[R];
void prepare() {
    for (int i=0; i<R; ++i) {
        for (int t=0; t<T; ++t) normals[i] |= bit((i+R-t)%R);
        for (int j=0; j<R; ++j) for (int k=0; k<R; ++k) {
            array<int,3> u{i,j,k};
            sort(u.begin(),u.end());
            int x=u[1]-u[0], y=u[2]-u[1], z=R+u[0]-u[2];
            if (min({x,y,z})>=2 && max({x,y,z})<=T)
                allowed[i][j] |= bit(k);
        }
    }
}

// The positions p<q in a list of selected words name an unordered pair.
// A domain records the possible directions from p to q.
int edge(int p, int q) { return pairs(q)+p; }
struct Domains {
    Bits ray[E]{};
};
int startpoint[E], endpoint[E];
Bits label[size_goal], changes[T];
void select_points(int n) {
    fill_n(changes,T,0u);
    for (int p=0; p<n; ++p) {
        Bits m=(label[p]^turn(label[p],R-1)) & halfmask;
        assert(popcount(m)==3);
        while (m) changes[take(m)] |= bit(p);
    }
}
bool triangles(Domains &d, int n, int first) {
    // Only triangles whose last vertex is new need the first pass.
    // A change to a pair with last vertex j reopens all levels >= j.
    while (first<n) {
        int again=n;
        for (int k=max(2,first); k<n; ++k)
            for (int j=1; j<k; ++j) for (int i=0; i<j; ++i) {
                Bits &x=d.ray[edge(i,j)], &y=d.ray[edge(j,k)], &r=d.ray[edge(i,k)];
                Bits z=reverse_ray(r);
                Bits a=0,b=0,c=0;
                for (Bits u=x; u;) {
                    int p=take(u);
                    for (Bits v=y; v;) {
                        int q=take(v);
                        Bits w=allowed[p][q] & z;
                        if (w) {
                            a |= bit(p);
                            b |= bit(q);
                            c |= w;
                        }
                    }
                }
                if (!a) return false;
                if (x!=a) { x=a; again=min(again,j); }
                if (y!=b || z!=c) { y=b; r=reverse_ray(c); again=min(again,k); }
            }
        first=again;
    }
    return true;
}

// Precedence at switches. Vertices of this graph are pairs (point,layer).
// An arc always goes up two layers modulo 11.
struct Crossing {
    int i, j;      // incoming and outgoing layers
    Bits lower, upper;
};
struct Order {
    Bits before[size_goal][size_goal];
    Bits from[T][size_goal];  // direct predecessors in the previous layer

    Crossing required(int e, int t) const {
        int p=startpoint[e], q=endpoint[e], i=t%T, j=(i+2)%T;
        if (t>=T) swap(p,q);
        Bits ends=bit(p)|bit(q);
        Bits upper=changes[j]&ends;
        Bits lower=changes[i]&ends;
        if (upper) {
            for (Bits m=changes[i]&~ends; m;) {
                int u=take(m);
                if (before[p][u]&before[u][q]&bit(i)) lower |= bit(u);
            }
        }
        return {i,j,lower,upper};
    }

    bool build(const Domains &d, int n) {
        for (int i=0; i<T; ++i)
            for (Bits x=changes[i]; x;) {
                int v=take(x);
                from[i][v]=changes[(i+T-2)%T]&bit(v);
            }
        for (int e=0; e<pairs(n); ++e) {
            Bits forced=full;
            for (Bits x=d.ray[e]; x;) forced &= normals[take(x)];
            int p=startpoint[e], q=endpoint[e];
            before[p][q]=forced;
            before[q][p]=reverse_ray(forced);
        }
        for (int e=0; e<pairs(n); ++e) if (has_single_bit(d.ray[e])) {
            auto [i,j,x,y]=required(e,countr_zero(d.ray[e]));
            while (y) from[j][take(y)] |= x;
        }
        // Repeatedly discard sources. Every cycle visits every layer.
        Bits left[T];
        copy_n(changes,T,left);
        int i=0, quiet=0;
        while (quiet<T) {
            if (!left[i]) return true;
            int j=(i+2)%T;
            Bits keep=0;
            for (Bits x=left[j]; x;) {
                int v=take(x);
                if (from[j][v]&left[i]) keep |= bit(v);
            }
            quiet=(keep==left[j] ? quiet+1 : 0);
            left[j]=keep;
            i=j;
        }
        return false;
    }
};

// For the remaining families, also test individual sectors. An option
// with a new arc closing a directed path cannot occur.
bool propagate(Domains &d) {
    constexpr int n=size_goal;
    Order order;
    for (;;) {
        if (!triangles(d,n,0) || !order.build(d,n)) return false;
        int number[T][n], count=0;
        for (int i=0; i<T; ++i)
            for (Bits z=changes[i]; z;) number[i][take(z)]=count++;
        assert(count==63);
        Count anc[63]{};
        for (int i=0; i<T; ++i) {
            int j=(i+2)%T;
            for (Bits z=changes[j]; z;) {
                int v=take(z);
                for (Bits x=order.from[j][v]; x;)
                    anc[number[j][v]] |= Count(1)<<number[i][take(x)];
            }
        }
        for (int v=0; v<count; ++v)
            for (int w=0; w<count; ++w)
                if ((anc[w]>>v)&1) anc[w] |= anc[v];
        bool again=false;
        for (int e=0; e<E; ++e) if (!has_single_bit(d.ray[e])) {
            for (Bits m=d.ray[e]; m;) {
                int t=take(m);
                auto [i,j,x,y]=order.required(e,t);
                Count sources=0;
                while (x) sources |= anc[number[i][take(x)]];
                while (y) if ((sources>>number[j][take(y)])&1) {
                    d.ray[e] &= ~bit(t);
                    if (!d.ray[e]) return false;
                    again=true;
                    break;
                }
            }
        }
        if (!again) return true;
    }
}
bool possible(Domains d) {
    if (!propagate(d)) return false;
    // A failed test with a sector pinned deletes just that sector.
    for (;;) {
        bool again=false;
        for (int e=0; e<E; ++e) {
            for (Bits m=d.ray[e]; m && !has_single_bit(d.ray[e]);) {
                int t=take(m);
                if (!(d.ray[e]&bit(t))) continue;
                Domains trial=d;
                trial.ray[e]=bit(t);
                if (!propagate(trial)) {
                    d.ray[e] &= ~bit(t);
                    if (!propagate(d)) return false;
                    again=true;
                }
            }
        }
        if (!again) return true;
    }
}

// Columns of the circular table. Compute every compatibility directly.
// All allowed words must occur exactly once in these columns.
Bits col[R][W];
using State=array<int,3>;
vector<State> states;
vector<vector<int>> followers;
vector<int> weights;
array<int,4> key(int u) {
    auto [a,b,c]=states[u];
    return {weights[u],a,b,c};
}
void table() {
    int seed[W]={12,1150,1662,1048,1592,1560,1080};
    set<Bits> needed;
    for (int x=0; x<(1<<T); ++x) {
        Bits w=extend(x), f=w^turn(w,1);
        if (popcount(f)==6 && !(f&turn(f,1))) needed.insert(w);
    }
    assert(needed.size()==154);
    for (int i=0; i<R; ++i) for (int j=0; j<W; ++j) {
        col[i][j]=turn(extend(seed[j]),(15*i)%R);
        assert(needed.erase(col[i][j])==1);
    }
    assert(needed.empty());
    bool ok[4][128][128]{};
    for (int k=0; k<4; ++k) for (Bits a=0; a<128; ++a) for (Bits b=0; b<128; ++b) {
        bool good=true;
        for (Bits x=a; x;) {
            int p=take(x);
            for (Bits y=b; y;) {
                int q=take(y);
                if ((k || p!=q) && !slots(col[0][p],col[k][q])) good=false;
            }
        }
        ok[k][a][b]=good;
    }
    // Distances in the opposite direction follow by symmetry of compatibility.
    for (int k=4; k<=R-4; ++k)
        for (Bits a : col[0]) for (Bits b : col[k]) assert(slots(a,b));
    vector<int> usable;
    for (int a=0; a<128; ++a) if (ok[0][a][a]) usable.push_back(a);
    map<State,int> id;
    for (int a:usable) for (int b:usable) for (int c:usable)
        if (ok[1][a][b] && ok[2][a][c] && ok[1][b][c]) {
            id[{a,b,c}]=states.size();
            states.push_back({a,b,c});
            weights.push_back(popcount(Bits(a))+popcount(Bits(b))+popcount(Bits(c)));
        }
    int transitions=0;
    for (auto [a,b,c]:states) {
        followers.emplace_back();
        for (int d:usable) if (ok[3][a][d] && ok[2][b][d] && ok[1][c][d]) {
            followers.back().push_back(id.at({b,c,d}));
            ++transitions;
        }
    }
    assert(usable.size()==27 && states.size()==730 && transitions==2854);
}


// Enumerate closed walks starting at a maximal state. The table bounds
// the number of points remaining, including the first column of each
// successive state but omitting the final copy of the origin.
vector<int> best[R+1];
Count nodes=0, finalists=0, survivors=0;
bool screen(Domains &d, int n, int old) {
    for (int e=pairs(old); e<pairs(n); ++e) {
        d.ray[e]=slots(label[startpoint[e]],label[endpoint[e]]);
        assert(d.ray[e]);
    }
    select_points(n);
    Order order;
    return triangles(d,n,old) && order.build(d,n);
}
void visit(int u, int t, int m, int old, const Domains &prefix) {
    ++nodes;
    auto [a,b,c]=states[u];
    auto append=[&](int i, Bits x) {
        while (x) {
            if (m==size_goal) return false;
            label[m++]=col[i][take(x)];
        }
        return true;
    };
    if (!t && (!append(0,a) || !append(1,b))) return;
    if (!append(t+2,c)) return;
    Domains d;
    const Domains *pass=&prefix;
    if ((m>=10 && m>=old+2) || (m==size_goal && m!=old)) {
        d=prefix;
        if (!screen(d,m,old)) return;
        old=m;
        pass=&d;
    }
    if (t==R-3) {
        if (m==size_goal) {
            ++finalists;
            if (possible(*pass)) {
                ++survivors;
                for (Bits x:label) cout<<(x&halfmask)<<' ';
                cout<<endl;
            }
        }
        return;
    }
    int prefix_count=m-popcount(Bits(b))-popcount(Bits(c));
    for (int v:followers[u])
        if (prefix_count+best[R-t-1][v]>=size_goal) visit(v,t+1,m,old,*pass);
}
void search(int origin) {
    best[0].assign(states.size(),-1000);
    best[0][origin]=0;
    for (int t=1; t<=R; ++t) {
        best[t].assign(states.size(),-1000);
        for (int u=0; u<int(states.size()); ++u) if (key(u)<=key(origin)) {
            int w=popcount(Bits(states[u][0]));
            for (int v:followers[u])
                best[t][u]=max(best[t][u],w+best[t-1][v]);
        }
    }
    if (best[R][origin]>=size_goal) visit(origin,0,0,0,Domains{});
}
int main() {
    prepare();
    table();
    for (int q=1; q<size_goal; ++q) for (int p=0; p<q; ++p) {
        startpoint[edge(p,q)]=p;
        endpoint[edge(p,q)]=q;
    }
    // A possible 20-point family from successive binary displacements.
    int control[]={831,975,207,783,1011,243,51,963,195,771,
                   1276,1852,1084,1996,1804,1036,1264,1840,1072,1216};
    for (int i=0; i<20; ++i) label[i]=extend(control[i]);
    Domains d;
    assert(screen(d,20,0));
    for (int u=0; u<int(states.size()); ++u) {
        Count old=nodes;
        search(u);
        if (nodes!=old) cerr<<"State "<<u<<", nodes "<<nodes<<", final tests "<<finalists<<endl;
    }
    cout<<"Nodes "<<nodes<<", final tests "<<finalists<<", remaining "<<survivors<<endl;
    assert(survivors==0);
}
