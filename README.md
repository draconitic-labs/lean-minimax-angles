# Minimax angles for 9 through 64 points

The [sixth interval](six/) has sharp guarantees of $9\pi/11$ for 33 through 40 points and $5\pi/6$ for 41 through 64. The [nine-page proof](six/angles.pdf) bounds the number of points of each of three types. Two of the bounds are geometric. The third uses finite searches.

The [fifth interval](five/) has sharp guarantees of 140° for 17 through 20 points and 144° for 21 through 32. The [proof](five/angles.pdf) uses a finite search and an independently checkable SAT certificate.

## Lean proofs for nine through sixteen points

Every set of nine points in the plane determines an angle of at least $5\pi/7$. With eleven points the guarantee rises to $3\pi/4$. The two thresholds are sharp.

The Lean theorem [`Minimax.sendov_four`](Minimax.lean) gives the largest angle that must occur among triples of distinct points.

| Number of points | Sharp guarantee |
| --- | --- |
| 9, 10 | $5\pi/7$ |
| 11 through 16 | $3\pi/4$ |

Blagovest Sendov established this interval in *On a conjecture of P. Erdős and G. Szekeres*, C. R. Acad. Bulgare Sci. 45 (1992), 17–20. See also the [introduction and reference 8 of his 1995 paper](https://real-j.mtak.hu/7467/1/ActaMathHung_69.pdf#page=29). This proof uses a finite search over directions for the lower bounds. The upper bounds, monotonicity and the definition of `minimaxAngle` come from [Eonwoo Yoo's formalization](https://github.com/yooeonwoo/erdos-504-sendov-lean/tree/6337ae271a3150a90953e281a066e7e88f03abed). The general interval formula in [Erdős problem 504](https://www.erdosproblems.com/504) is outside this result.

## Why a search over directions suffices

Measure angles in units of $\pi/T$. Take $(N,T)=(9,7)$ or $(11,8)$. Suppose every angle in a set of $N$ points is strictly smaller than $T-2$ in these units. This excludes collinear triples.

[Put a supporting edge at the bottom](Minimax/Order.lean) and label the points in order of increasing height, breaking ties from left to right. All forward directions $d_{ij}$ lie in $[0,T)$, and $d_{01}=0$.

For $i<j<k$, write $p=d_{ij}$, $q=d_{jk}$ and $r=d_{ik}$. The [three angles](Minimax/Geometry.lean) are $|r-p|$, $T-|p-q|$ and $|q-r|$. Their sum is $T$ and they are positive. Hence either $p<r<q$ or $q<r<p$. In the first case the conditions reduce to

$$
p<r,\quad r<q,\quad p+2<q,\quad q+2-T<r,\quad r+2-T<p.
$$

The second case interchanges $p$ and $q$. Every strict comparison has the form $x+w<y$ with integer $w$. Summing around a cycle of nonnegative total weight gives a contradiction. The comparison $d_{01}\le d_{ij}$ may be weak, so each cycle must use at least one strict inequality.

## The two certificates

| File | Splits | Contradictions | Inequalities used |
| --- | ---: | ---: | ---: |
| [Nine points](Minimax/nine.tree) | 4,015 | 4,016 | 22,548 |
| [Eleven points](Minimax/eleven.tree) | 10,905 | 10,906 | 55,801 |

The [reader](Minimax/Certificate.lean) builds ordinary proof terms from the [inequality lemmas](Minimax/System.lean). Lean checks every triangle index, both branches of each split, the endpoints of each arc, every hypothesis used and the final weight. The checker needs no solver, floating-point arithmetic or native evaluation.

Trees are in preorder. A number branches on a triangle, indexed from zero in increasing order of $(k,j,i)$. A line starting with `!` closes a leaf. Codes below 4096 are base comparisons $64x+y$, using edge indices $j(j-1)/2+i$. For all other codes, subtract 4096 and read $10t+5b+a$, where $t$ is the triangle, $b$ chooses its orientation and $a$ selects one of the five comparisons in the displayed order.

## Reproduce the proof

The root project pins Lean and Mathlib to 4.36.0 and fixes the upstream geometry package at a specific revision. Build and inspect the theorem from the repository root.

```sh
lake exe cache get
lake build Minimax
lake env lean Check.lean
lake env leanchecker --fresh Minimax
```

The four axiom reports from [Check.lean](Check.lean) list only `propext`, `Classical.choice` and `Quot.sound`. To reproduce the search as well, compile the [optional generator](tools/generate.cpp) with a C++17 compiler.

```sh
mkdir -p out
c++ -std=c++17 -O3 tools/generate.cpp -o out/generate
out/generate 9 7 | cmp - Minimax/nine.tree
out/generate 11 8 | cmp - Minimax/eleven.tree
```
