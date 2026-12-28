/* Branch on the order of the three slopes. Each leaf of the output is
   a cycle of difference inequalities, at least one strict. The Lean proof
   checker infers the real-valued endpoints and the integer increment of each
   arc. */
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <utility>
#include <vector>
using namespace std;
constexpr int M = 64, K = 220, FIRST = M * M;
int N, T, m, id[M][M];
struct Arc {
  int x, y, w;
};
struct Triangle {
  int i, j, k;
};
vector<Triangle> tri;
Arc edges[FIRST + K * 10];
long long ntest = 0, forced = 0, nend = 0;
struct Proof {
  int var = -1; // -1 denotes a closed leaf
  bitset<K> needs;
  unique_ptr<Proof> l, r;
  vector<int> path;
};
using Tree = unique_ptr<Proof>;
struct State {
  short d[M][M],
      first[M][M]; // strictly greater by d, start of a witnessing path
  bitset<K> fixed;
  void init() {
    for (int x = 0; x < m; x++)
      for (int y = 0; y < m; y++) {
        int index = x * M + y;
        edges[index] = {x, y, (x == 0 ? 0 : -T)};
        d[x][y] = x == y ? -100 : edges[index].w;
        first[x][y] = index;
      }
  }
  Tree extend(int literal) {
    // Insert the five consequences of this turn one at a time.
    // A new inconsistent cycle has to contain the new arc.
    for (int offset = 0; offset < 5; ++offset) {
      int code = FIRST + literal * 5 + offset;
      auto [p, q, c] = edges[code];
      if (d[p][q] >= c)
        continue;
      if (d[q][p] + c >= 0) {
        auto v = make_unique<Proof>();
        ++nend;
        v->path.push_back(code);
        int wt = c;
        for (int i = q; i != p;) {
          int a = first[i][p];
          assert(edges[a].x == i && edges[a].y != i);
          i = edges[a].y;
          wt += edges[a].w;
          v->path.push_back(a);
          assert(v->path.size() <= M);
        }
        for (auto a : v->path)
          if (a >= FIRST)
            v->needs.set((a - FIRST) / 10);
        assert(wt >= 0);
        return v;
      }
      // Update the maximum path weights for paths via p -> q.
      for (int i = 0; i < m; i++)
        if (i != q) {
          int w = (i == p ? 0 : d[i][p]) + c;
          if (d[i][q] >= w)
            continue;
          int fst = i == p ? code : first[i][p];
          d[i][q] = w;
          first[i][q] = fst;
          for (int j = 0; j < m; j++)
            if (i != j && d[i][j] < w + d[q][j]) {
              d[i][j] = w + d[q][j];
              first[i][j] = fst;
            }
        }
    }
    return nullptr;
  }
  bool allowed(int literal) const {
    for (int j = 0; j < 5; j++) {
      auto [x, y, w] = edges[FIRST + literal * 5 + j];
      if (d[y][x] + w >= 0)
        return false;
    }
    return true;
  }
};
Tree prove(State &s) {
  ++ntest;
  int best = -1, next = -1;
  for (int i = 0; i < (int)tri.size(); i++)
    if (!s.fixed[i]) {
      bool a = s.allowed(2 * i), b = s.allowed(2 * i + 1);
      if (!a && !b) {
        next = i;
        break;
      }
      if ((!a || !b) && next < 0)
        next = i;
      if (best < 0)
        best = i;
    }
  if (next < 0)
    next = best;
  else
    forced++;
  if (next < 0) {
    fprintf(stderr, "unresolved branch\n");
    exit(4);
  }
  s.fixed.set(next);
  auto v = make_unique<Proof>();
  v->var = next;
  {
    auto t = make_unique<State>(s);
    v->l = t->extend(2 * next);
    if (!v->l)
      v->l = prove(*t);
  }
  // If a contradiction did not use this choice, avoid the split.
  if (!v->l->needs.test(next))
    return std::move(v->l);
  v->r = s.extend(2 * next + 1);
  if (!v->r)
    v->r = prove(s);
  if (!v->r->needs.test(next))
    return std::move(v->r);
  v->needs = (v->l->needs | v->r->needs);
  v->needs.reset(next);
  return v;
}
int used = 0, lits = 0, dep = 0, fmax0 = 0;
void emit(Tree &v, int depth = 0) {
  dep = max(dep, depth);
  fmax0 = max(fmax0, (int)v->needs.count());
  if (v->var < 0) {
    printf("!");
    for (int a : v->path)
      printf(" %d", a);
    printf("\n");
    lits += v->path.size();
    return;
  }
  used++;
  printf("%d\n", v->var);
  emit(v->l, depth + 1);
  emit(v->r, depth + 1);
}
int main(int argc, char **argv) {
  if (argc != 3)
    return 2;
  N = atoi(argv[1]);
  T = atoi(argv[2]);
  if (N < 3 || N > 11 || T < 3 || T > 8)
    return 2;
  for (int j = 1; j < N; j++)
    for (int i = 0; i < j; i++)
      id[i][j] = m++;
  for (int k = 2; k < N; k++)
    for (int j = 1; j < k; j++)
      for (int i = 0; i < j; i++) {
        int p = id[i][j], q = id[j][k], r = id[i][k];
        int pos = FIRST + 10 * tri.size();
        for (int o = 0; o < 2; o++) {
          for (auto e : array<Arc, 5>{{{p, r, 0},
                                       {r, q, 0},
                                       {p, q, 2},
                                       {q, r, 2 - T},
                                       {r, p, 2 - T}}})
            edges[pos++] = e;
          swap(p, q);
        }
        tri.push_back({i, j, k});
      }
  State s;
  s.init();
  Tree v = prove(s);
  assert(!v->needs.any());
  emit(v);
  fprintf(stderr,
          "%d %d evaluated %lld forced %lld branches %d arcs %d depth %d "
          "hypotheses %d\n",
          N, T, ntest, forced, used, lits, dep, fmax0);
}
