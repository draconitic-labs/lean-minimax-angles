# The sharp angles for 17 through 32 points

A set of 17 points in the plane always contains a 140° angle or a larger one. At 21 points the guarantee rises to 144°. Both values are sharp in the sense of the infimum over configurations.

| Number of points | Infimum of the largest angle |
| --- | --- |
| 17 through 20 | $7\pi/9$ |
| 21 through 32 | $4\pi/5$ |

[Read the six-page proof](angles.pdf) or [inspect the source](angles.tex). The values agree with the fifth interval of [Sendov's formula](https://doi.org/10.1007/BF01874605). [Eonwoo Yoo's Lean proofs](https://github.com/yooeonwoo/erdos-504-sendov-lean/tree/6337ae271a3150a90953e281a066e7e88f03abed) supply the upper bounds. The two lower bounds below use finite computations and the geometric reduction in the paper. The Lean development in the parent folder covers the preceding interval, from 9 to 16.

## Reproduce the 17-point calculation

The exhaustive search uses only integer arithmetic and the Rust standard library. Run these commands from this directory.

```sh
rustc --edition=2021 -O -C overflow-checks=yes seventeen.rs -o /tmp/seventeen
/tmp/seventeen
```

The program first tests a possible family for 16 points. It rules out a subset of thirteen words with three sign changes per half-turn. For twelve or eleven such words every orbit fails. The remaining cases test 55,080 and 72,171 full families respectively. A surviving 17-point case would cause an assertion failure. The final line of a successful run reads `Seventeen points excluded`.

## Check the 21-point certificate

Generate the clauses with Python 3 and send the supplied binary LRAT proof to [Peter Lammich's verified checker](https://github.com/lammich/lrat_isa/tree/99b832b501f473f7890f20b99755b5ace86eae48). The formula generator has no external dependencies.

```sh
python3 directions.py 5 21 > s21.cnf
head -1 s21.cnf
sha256sum s21.cnf
xz -dc s21.lrat.xz | lrat_isa s21.cnf
```

The header is `p cnf 42204 504975`. The SHA-256 digest of the DIMACS file is `f402aa00c49cde52b5fd0816a0f417d94d7bfec1e1a6978ea15de1e1429f1afe`. The final command should print `s VERIFIED UNSAT`. It checks the Boolean contradiction. The proof that each hypothetical configuration yields a satisfying assignment is on pages 1, 2, 5 and 6 of the paper.

For a fresh proof, use [CaDiCaL](https://github.com/arminbiere/cadical) with binary LRAT output. Version 2.1.2 produced the supplied certificate.

```sh
cadical -n -q --lrat s21.cnf fresh.lrat
lrat_isa s21.cnf fresh.lrat
```

CaDiCaL returns status 20 for unsatisfiability and 10 for satisfiability. As controls, the inputs `4 10` and `5 20` give satisfiable formulas, and `4 11` gives an unsatisfiable one. A satisfying assignment alone does not prove geometric realizability.

The interval formula for general $N$ in [Erdős problem 504](https://www.erdosproblems.com/504) remains outside this result.
