# What the Lean files prove

The eight proof modules contain 54 named theorems and lemmas. The import file `Orbit.lean` collects them. Scope refers to version 1.0 of [the paper](../paper.pdf).

| Module | Results and hypotheses |
| --- | --- |
| [Circulant](Orbit/Circulant.lean) | Algebra for the finite bilinear model in Section 2, including associativity, inverses, translation and the signed value on a pair of coordinate vectors. |
| [Period](Orbit/Period.lean) | A power of a given base at least two isolates the signed residues of bounded positive distances from different factorials. |
| [Choice](Orbit/Choice.lean) | Section 3.2. Given the far endpoint, coherent residues and the relations for crossed-out indices in any finite group, `recover_choice` finds a change at a surviving index. Also checks the step differences. |
| [Sparse](Orbit/Sparse.lean) | Lemma 3.1 and the last bound of Section 3.3 at the level of integral truncations. The digit schedule is 1 plus the 2-adic valuation at every positive position. `step_precision` proves the same explicit exponent works for every step after denominators are cleared. |
| [Slope](Orbit/Slope.lean) | Section 6.1. Size bounds and the affine nonvanishing test at square exponents. The stable residue theorem takes a congruence as input. |
| [Cutoff](Orbit/Cutoff.lean) | Factorial divisibility at the safe cutoff, compatibility with larger powers, and a counterexample to a shorter cutoff. |
| [Gates](Orbit/Gates.lean) | Sections 2, 5 and 7. A root moves any point moved by its power. Finite groups kill distant markers, and divisibility obstructs a small separating image. |
| [Stages](Orbit/Stages.lean) | Sections 6 and 7. The finite implications for two possible change times, the late assignment and the finite cancellation window, given the stated event or group data. |

The group presentations, actual construction of the simultaneous residues, passage to the infinite groups, oracle procedures, compactness arguments and classification theorems are proved in the manuscript. No theorem at the level of the full classifications is claimed as a Lean result.

## Reproduction

Use Lean 4.19.0 through elan, Python 3.10 or newer, and the exact mathlib revision in [lakefile.toml](lakefile.toml). From this directory run

```text
lake update
lake exe cache get
lake env python verify.py --report reproduced.txt
```

A configured LEAN_PATH containing the compiled libraries of the pinned mathlib revision and its dependencies also works with `python verify.py --lean /path/to/lean --report reproduced.txt`. The report records the Lean version, source hashes and the exact output dependencies of each named result. A platform change can change the version line.

The verifier copies the sources into a fresh directory, builds with warnings as errors, checks the list of named results against the axiom report and permits only `propext`, `Quot.sound` and `Classical.choice`. The [release report](verification.txt) was reproduced in a second clean source directory. The two [finite checks](../checks/) are independent Python programs.