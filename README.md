# Prime-distance labelings of circulant graphs

This repository contains the paper, companion papers, and Lean 4 formalization for the
classification of prime-distance labelings of circulant graphs `Circ(n,k)`.

For integers `2 <= k <= n/2`, the classification is:

- if `n` is odd and `k = 2`, there is no prime-distance labeling;
- if `n` is odd and `k = (n-1)/2`, there is no prime-distance labeling;
- if `(n,k) = (6,2)`, there is no prime-distance labeling;
- otherwise there is a prime-distance labeling.

The original question is Conjecture 18 of Laison, Starr, and Walker.  The paper also
records stronger finite-range bounds and several independent constructions.

## Important scope

The Lean development contains the full classification infrastructure and the
necessity direction without extra mathematical inputs.  The sufficiency direction is
parameterized by two published analytic inputs, recorded in the Lean source as
`SimpleForms` (a Green--Tao finite-complexity linear-forms statement) and
`ReducedResidues.DHL50` (a Polymath statement on shifted primes).  These are explicit
parameters, not new axioms, and this repository does not reprove the two analytic
papers.  See `paper/Proof.md` and the companion papers for the precise statements.

## Contents

- `paper/classification.pdf` and `paper/classification.tex`: main 10-page paper.
- `paper/Proof.md`: Chinese proof narrative.
- `papers/`: the companion papers and proof notes for the individual constructions.
- `lean/`: the Lean 4 source of the `JointPD` development, including its Lake
  manifest and toolchain lock.

## Build

The Lean project is pinned to Lean `4.36.0` and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```bash
cd lean
lake exe cache get
lake build
```

Do not run `lake update`; the manifest is the version lock.  The repository contains
only source and paper files, not build artifacts or a Lean installation.

## Provenance

The mathematical sources and the Lean development were produced in a private research
workflow and are published here as a public research archive.  The paper cites the
published Green--Tao and Polymath results used by the sufficiency argument.  Mathlib is
used under its own Apache-2.0 license.  No new blanket license is asserted over the
papers or source; see `NOTICE.md`.
