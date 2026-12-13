# Prime distance labelings of even-order circulants

Start with the [17-page English paper](manuscript/prime-distance-even-order.pdf),
its [editable TeX](manuscript/prime-distance-even-order.tex), or the
[complete Chinese proof](chinese/even-order.md). The two empty TeX commands
`AuthorName` and `AuthorAffiliation` control the byline. Compile twice with
pdfLaTeX. No external figures or bibliography database are required.
The [seed records](supplements/odd-height/seeds.json) are the numerical
supplement to Section 14 and should accompany the paper.

## Main result

For **every even $n$**, $2\le k$ and $2k\le n$, there is a single injection
$F:\mathbb Z/n\mathbb Z\to\mathbb Z$ making $|F(x+s)-F(x)|$ prime for every
$x$ and $s\in\{1,-1,k,-k\}$ **if and only if $(n,k)\ne(6,2)$**.
Nonedges impose no restrictions. Neither the gcd nor the residues of
the reduced height are restricted. This is the even-order part of
[Laison–Starr–Walker, Conjecture 18, p. 15](https://arxiv.org/pdf/2106.02177#page=15),
not the entire odd-order problem.

The mathematical theorem uses [Green and Tao, Corollary 1.7, p. 1763](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n3-p08-p.pdf#page=13).
Sections 5–6 justify the exact fixed-system implication by the published
unconditional result. In Lean the implication is an **explicit premise**,
not a new logical axiom and not proved in this archive. The classification
does not use DHL, a conjecture on prime pairs or an assumed graph theorem.
A clean axiom report alone would not establish this distinction: read the
types below.

| Scope | Lean entry | external mathematical premise |
|---|---|---|
| Six vertices, arbitrary integer labels | `DivisiblePD.NoSix.no_six` | none |
| Divisibility branch, positive cases | `DivisiblePD.positive` | none |
| Even order, odd step | `EvenOrder.odd_step` | none |
| Width-two strip reductions | `OddHeight.branches` | none; gives a disjunction, not all existence |
| Infinite and finite lattice steps | `OddHeight.lattice`, `OddHeight.finite_tail` | none |
| Odd $h$, $2\le t<h/2$, $\gcd(h,t)=1$ | `EvenOrder.raw_width` | WideForms |
| All normalized even orders, undirected adjacency | `EvenOrder.raw` | WideForms |
| Same, explicit signed integer steps | `EvenOrder.signed` | WideForms |
| Same, expanded premise | `EvenOrder.checked` | WideForms spelled out |

[OORaw.lean](lean/OORaw.lean) states both original-coordinate contracts.
The [expanded audit](lean/OOAudit.lean) gives the precise quantifiers of
the input; [OHInput.lean](lean/OHInput.lean) specializes it to the older
two-offset interface. [EPSystem.lean](lean/EPSystem.lean) defines the
absolute value for each form. Offsets and required separations are now
sixteen, not two. The coset lemma in [OHGeometry.lean](lean/OHGeometry.lean)
uses only integer arguments, including at small vector size. No lattice
assertion is left as an external premise.

## Construct or check words

The root-level **even_order.py** is the current entry point, using integer
arithmetic and the Python standard library. Run from this directory with
Python 3.10 or later and assertions enabled. The default emits a JSON list
in the original cyclic order or `null` for the unique obstruction.
Classification alone performs no search.

```sh
python3 -B even_order.py 6 2 --classify
python3 -B even_order.py 156 56 --classify
python3 -B even_order.py 156 56 > word.json
python3 -B even_order.py 156 56 --check word.json
python3 -B even_order.py 78 28 --check examples/even-order/78-28.json
```

The checker requires exactly $n$ distinct integers, allows negative
labels and tests all $4n$ directed steps. See [12 saved examples](records/even-order.log).
The width-two odd-height constructor in `supplements/odd-height/`
uses arguments **h t**, not **n k**. The root command handles reduction
and widening. The finite strips use no search. For the other cases a
growing-box search is complete in principle, with no feasible worst-case
bound. For odd $k$, it uses a computational alternative to the elementary
staircase: assign each individual vertex residue $x\bmod 2$ modulo six,
collapse any duplicate unordered edge, and apply the simple support
argument of Sections 5–6 with zero offsets. At larger primes the same
two colors work. For even reduced height a quick paired search precedes
the exhaustive fallback. No search failure is used as a negative proof.
The old `labels.py` remains unchanged for earlier results, not as the new
even-order recognizer.

## Verification

```sh
sha256sum -c --quiet SHA256SUMS
python3 -B checks/run.py
python3 -B checks/paper.py
```

The second command verifies the manifest, prior sources, the geometry
archive and its locks, the generated Lean words and small lookup, earlier
certificate tables, the saved replay and the example suite. It also checks
9,092 reduced inputs through odd height 301, testing either the strip
words or the local block construction. This is a regression, not the
unbounded proof. The last command compares numerical tables from the PDF
with the source data and additionally needs Poppler's `pdftotext`.
Neither command reruns Lean. To generate the Lean encodings independently,
`python3 -B supplements/odd-generator.py` compares all eleven generated
sources without writing; the optional `--write` rewrites them.

The retained [joint transcript](records/clean.log) covers 192 modules,
428 axiom reports on 426 distinct declarations, and one official
`leanchecker` replay per project module. It contains no placeholder proofs
or nonstandard axioms; the allowed logical principles are `propext`,
`Classical.choice` and `Quot.sound`. The old 160 modules are unchanged.
[The dependency graph](provenance/order-graph.json) and
[the source inventory](provenance/order-origins.tsv) identify the
50-module main closure, 36-module odd-height closure and 48-module
classification closure. The remaining material in the full tree includes
older residue results and auxiliary audits.

For a fresh Lean check on Linux, use Git, Python, and either Elan or Lean
4.36.0 with Lake and leanchecker on PATH. The release used Lean commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Use the committed Lake lock;
do not update it. To prepare only the required import closure with network
access to the public upstreams:

```sh
cd lean
lake exe cache get Mathlib.Data.Nat.Prime.Basic Mathlib.Data.ZMod.Basic Mathlib.Tactic.SplitIfs Mathlib.Data.Finset.Max Mathlib.Data.Nat.Prime.Infinite Mathlib.Data.Set.Finite.Basic Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Union Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
cd ..
python3 -B -u replay.py --jobs 2
```

If the nine pinned checkouts and matching caches already exist:

```sh
python3 -B -u replay.py --packages /path/to/project/.lake/packages --jobs 2
```

The latter is the offline proof entry point. An optional `--work NEW_DIRECTORY`
retains the generated objects and refuses an existing directory. Use
`--jobs 1` on memory-constrained machines. The run stops on wrong versions,
stale project objects, a warning, a failed compile or replay, an unexpected
axiom, or a discrepancy in the report count. A full run ends in
`PASS: clean compilation and official leanchecker replay of 192 modules.`


## Earlier claims and source history

For $g=\gcd(n,k)$, $h=n/g$, $t=k/g$, the older four-class condition is
$g\ge2$ and $t$ divides one of $h-1,h+1,h-2,h+2$. The classification
there has a separate proof using the published Polymath DHL[50,2] as
an explicit input. The optional `EvenOrder.enlarged` joins that domain
to all even orders, so its signature includes both analytic inputs.
**Do not use that signature as the dependency statement for the main
theorem.** The [earlier article](supplements/earlier-paper/prime-distance-height.pdf)
and [Chinese table](chinese/height.md) describe the predecessor's scope.
Their original stage counts are historical.

With the recursively certified primes $P=11\cdot10^{53}+4553$ and $P+6$,
the following retained results require neither analytic premise:

* Four classes: $t\le55\cdot10^{49}+1$, `PairUnion.four`.
* $g\ge2$ and $t$ divides $h-2$ or $h+2$: $t\le\lfloor(P-1)/666\rfloor$,
  `PairUnion.two`.
* $g\ge2$, odd $t\ge5$, $h=2qt+2$ with $q\ge1$ or $h=2qt-2$ with $q\ge2$:
  $t\le\lfloor(P-1)/581\rfloor$, `PairUnion.original_finite`.

These sufficient cutoffs are not asserted optimal and are not unconditional
ranges for every odd order. Other earlier entries remain available.

* [Immediate input digests](provenance/order-inputs.sha256) and
  [lattice digests](provenance/lattice-inputs.sha256) identify the source
  artifacts. The former 160-module manifest is retained for provenance.
  The Lake package and target are renamed, with no dependency revision change.
* The geometry source and its small standalone source ZIP are included
  unchanged. The original odd-height source note describes the earlier
  pre-Lean stage and a real-slice lattice proof. The current manuscript
  follows the integer argument actually verified. Earlier papers, code,
  certificates and component archives are historical references, not
  additional prerequisites to obtain elsewhere.
* This is a source distribution: no Lean binaries, Git metadata, Mathlib
  builds or old project objects are bundled. The manifest covers every
  distributed file other than itself. Use the ZIP digest to identify this
  build, since PDFs and wall-clock logs need not reproduce byte-for-byte.

OpenAI Codex supplied constructions, reductions, lattice and component
proofs. OpenAI Dot implemented the remaining odd-height Lean graph proof,
integrated the original-coordinate statements, tested the full tree, and
prepared this manuscript and release. No priority, authorship by a human
mathematician or publication is asserted. Independent human review is
needed before external use.
