# The sharp angles for 33 through 64 points

Every planar set of 33 points contains an angle of at least $9\pi/11$ (about 147.27°). At 41 points the lower bound rises to $5\pi/6$ (150°). Both bounds are sharp as infima.

| Number of points | Infimum of the largest angle |
| --- | --- |
| 33 through 40 | $9\pi/11$ |
| 41 through 64 | $5\pi/6$ |

[Read the proof](angles.pdf) or [inspect its source](angles.tex). The two lower bounds match [Sendov's formula](https://doi.org/10.1007/BF01874605) on the sixth dyadic interval of [Erdős problem 504](https://www.erdosproblems.com/504). The upper bounds follow from the two constructions on page 9. See also [Eonwoo Yoo's Lean proofs of the upper bounds](https://github.com/yooeonwoo/erdos-504-sendov-lean/tree/6337ae271a3150a90953e281a066e7e88f03abed).

## Why these two calculations suffice

Suppose the largest angle is strictly smaller than the proposed bound. Record the rays out of each vertex and their opposites on a circle. A sign function separating those two sorts of marks changes once, three times or five times per half-turn. Pages 2–3 bound the one-change and five-change cases by geometry alone. Pages 4–5 give necessary conditions on the remaining vertices.

| Angle threshold | One change | Three changes | Five changes | Total at most |
| --- | ---: | ---: | ---: | ---: |
| $9\pi/11$ | 10 | 20 | 2 | 32 |
| $5\pi/6$ | 11 | 26 | 3 | 40 |

The geometric deductions are mathematical arguments in the paper. The first finite exclusion uses an exhaustive C++ search. The second uses a Boolean formula with a separately checkable proof of unsatisfiability. The Lean files in the parent folder concern 9 through 16 points.

## Check the 33-point bound

Build with C++20 and assertions enabled. Run all commands from this folder.

```sh
g++ -std=c++20 -O3 -march=native thirds.cpp -o thirds
./thirds
```

A positive control first checks a realizable family of 20 three-change words. The search enumerates cyclic lists of 21 such words, allowing repeats of a family under rotation. It prints progress on standard error and finishes with

```text
Nodes 703440432, final tests 2399326, remaining 0
```

The run here took about 88 CPU minutes with GCC 16 on a single core. A second build with Clang and undefined-behavior checks produced the same totals. Pages 6–7 describe the table, the bounds on extensions of a partial list and the tests on completed lists.

## Check the 41-point bound

Generate the formula on page 8 with Python 3. It has no external dependencies.

```sh
python3 six.py 27 > c27.cnf
head -1 c27.cnf
sha256sum c27.cnf
```

The header is `p cnf 13250 240830`. The SHA-256 digest is `f57d846f9583c00027395e705bb4aa83629d9df5a0b9ed0c5a433ebbb836de31`.

### Verify the published certificate

The [six-v1 release](https://github.com/draconitic-labs/lean-minimax-angles/releases/tag/six-v1) contains a trimmed binary LRAT proof. The download is 1,552,901,084 bytes. To verify it with [lrat_isa](https://github.com/lammich/lrat_isa/tree/99b832b501f473f7890f20b99755b5ace86eae48) after generating `c27.cnf` above, run the following commands in Bash.

```bash
set -e -o pipefail
curl -fL -o r27.lrat.xz https://github.com/draconitic-labs/lean-minimax-angles/releases/download/six-v1/r27.lrat.xz
echo '4f604f7b7dee8bfe9f664c1a3a443f5d51d6650e5c8d2efa94f7839fa258cbb0  r27.lrat.xz' | sha256sum -c -
xz -dc r27.lrat.xz | lrat_isa c27.cnf
```

Expect `s VERIFIED UNSAT`. Streaming the certificate skips writing the 3,472,337,741-byte uncompressed proof to disk. Its uncompressed SHA-256 digest is `adcfb2d80cd05c0f149c166fd25c55933b101146c18395804abf8ef548da7af3`.

### Regenerate the proof locally

To produce a fresh certificate, use [CaDiCaL](https://github.com/arminbiere/cadical) with binary LRAT output. The following example uses Bash and checks for exit status 20, meaning unsatisfiable.

```bash
status=0
cadical -n -q --lrat c27.cnf fresh.lrat || status=$?
test "$status" -eq 20 && lrat_isa c27.cnf fresh.lrat
```

The final line should read `s VERIFIED UNSAT`. [Peter Lammich's checker](https://github.com/lammich/lrat_isa/tree/99b832b501f473f7890f20b99755b5ace86eae48) verifies the binary proof, using code exported from Isabelle/HOL. CaDiCaL 2.1.2 took about 149 CPU minutes here and generated a 6,230,217,974-byte proof. Allow 7 GB of free disk space to regenerate it.

### Positive control for 26 words

The 40-point construction on page 9 has 26 three-change words. The supplied assignment uses those words and their sectors. Its 13,277 bits give variables 1 through 13,277 in order. Verify all 240,882 clauses directly with Python 3.

```sh
python3 six.py 26 > c26.cnf
python3 - <<'PY'
from pathlib import Path
bits = Path('control26.txt').read_text().strip()
assert len(bits) == 13277 and set(bits) == {'0', '1'}
with open('c26.cnf') as f:
    assert next(f).strip() == 'p cnf 13277 240882'
    for k, line in enumerate(f, start=1):
        *literals, end = map(int, line.split())
        assert end == 0 and all(0 < abs(x) <= len(bits) for x in literals)
        assert any((bits[abs(x)-1] == '1') == (x > 0) for x in literals), k
    assert k == 240882
print(k, 'clauses satisfied')
PY
```

Satisfiability only checks the finite necessary conditions. The construction gives the actual upper bound. The general conjecture for arbitrary numbers of points is outside these calculations.
