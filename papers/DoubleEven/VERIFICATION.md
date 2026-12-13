# Verification note and source map

Read [the English paper](manuscript/double-even-inverse.pdf) for the theorem and [the Chinese proof](chinese/Proof.md) for the original exposition. The main analytic premise is justified on paper, not hidden in a Lean axiom. Neither a theorem about odd steps nor a classification at even orders is used as a premise.

## Immutable inputs

- PrimeDistance-Double-Even-Inverse-Proof-Lean-20261213.zip (74,084 bytes), SHA-256 `e8e1e224074b80727a6499004e814bbaf35b2d48904397dd22b1ff9c94da89c9`. The input CRC and each of 35 manifest hashes were checked. The portable edition retains 34 of those 35 files unaltered, plus the exact historical manifest at history/original.sha256. Only the original distribution README, which contained a private storage identifier, is replaced. The mapping of original paths is Proof.md → chinese/Proof.md, *.log → history/*.log, and all other retained paths unchanged. Use the new top-level SHA256SUMS for this distribution.
- Three shared modules CTGrid, EPSystem and OHInput were compared byte for byte with PrimeDistance-Odd-Order-Odd-Step-Paper-and-Lean.zip (SHA-256 `382dd78c31fb8ce6e5316d6f4ccaede89f25ba37443f6c01247e5fd29e063ca0`). The remaining 20 project modules begin with DE. The historical audit is not counted as a module.
- Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All nine exact commits are in lean/lake-manifest.json. The manifest's own SHA-256 is `4c86dd58b24f322598387f1712bb2bc240d3cc01c2f33847a2c3c3d9016ebba8`. Git revisions, not a rebuild of the full third-party dependency tree, were checked. The independent project replay used those dependencies and prebuilt Mathlib objects.

## Evidence

The shipped replay.py was run in a new empty directory with LEAN_PATH limited to that directory and the external locked libraries. For each project module in order, the script calls the pinned Lean compiler followed by a fresh official leanchecker process. A nonzero status or unexpected replay name fails the run. See records/clean.log for the independent transcript. The historical run in history/rebuild.log used a different Lake procedure. No toolchains, dependency checkouts or .olean files are included.

- DEResult has 22 modules in its transitive closure, including itself. Adding DEExamples gives 23. Both lean/Audit.lean and checks/RawTypes.lean are audit commands only; neither introduces a new graph theorem. All 23 modules passed.
- 216 distinct named public lemmas/theorems have actual axiom reports, each using at most propext, Classical.choice and Quot.sound. Three private helper theorems are inside checked modules and are not separately counted. No placeholders or native decision shortcuts are used. This audit does not discharge an explicit parameter. See checks/RawTypes.lean for full target ascriptions and the printed definitions of PD, WideForms, WideWell, Form.value, Simple, Matching and Local.
- The general theorems take OddHeight.WideForms. Its graph application has z = 0. The paper justifies even the more general matching form from [Green and Tao, Corollary 1.7, p. 1763](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n3-p08-p.pdf#page=13). The red locations use the proof of [Laison, Starr and Walker, Theorem 16, Cases 2 and 6, pp. 13–14](https://arxiv.org/pdf/2106.02177#page=13).
- The two finite statements have no analytic hypothesis. Five full vectors are recorded; the two smaller ones are also checked in Lean. Both independent Python diagnostic runs matched the source transcripts byte for byte. The larger enumeration checks 12,216 triples, 16,475,448 positive-step edges, 14,815,840 forms and 7,395,704 blocks. It does not construct a full labeling for each of those triples. The sample tests do not stand in for the unbounded proof.

## Guide to the 20 DE modules

| Files (prefix DE omitted) | Role |
|---|---|
| Profile, Contact, Tail | Profile arithmetic, directed comparison at critical translates, infinite tails |
| Stair, Height, Data | Ordered sections, Lipschitz extension, parity adjustment, input chart |
| Plane, Color | Period lattice, short relations, descent of mod-2 and mod-3 colors |
| Seats, ContactsGraph, Member | Rectangular placement, repeated contact geometry, singleton completion |
| Red, Tiles, Local, Big | Red-edge coverage, internal checks, ordinary and special corner choices |
| Link, Count | Consistency on block pairs, local assignments at all primes |
| Wide, Result | Prime forms, separated translations, one integer injection and the four steps |
| Examples | Two explicit finite kernel witnesses |

## Running locally

From the unpacked root, use Python 3.10+ without optimization: `python3 -B checks/check.py` for offline evidence checks. This does not invoke Lean. To generate a labeling run `python3 -B verify.py --construct 21 8 8`. To repeat the diagnostic transcripts use `python3 -B verify.py 401 --vectors` and `python3 -B verify.py 1001`.

To repeat the kernel check, use Linux, Git, Python and the exact Lean release including Lake and leanchecker. With the dependencies already present:

```sh
python3 -B -u replay.py --packages /path/to/locked/.lake/packages --work ../NEW-DIRECTORY
```

The default --packages is lean/.lake/packages; omitting --work uses a new temporary directory. With elan installed, the following is a first-time online setup option, not the offline verification path used here:

```sh
cd lean
lake exe cache get Mathlib.Data.ZMod.Basic Mathlib.Data.Nat.Prime.Basic Mathlib.Tactic.SplitIfs
cd ..
python3 -B -u replay.py
```

For the article, run pdfLaTeX twice in manuscript/. The editable byline is blank. The computational and writing roles of the AI tools are described in the paper. This private collection makes no attribution of human authorship, no assertion of priority and no new license grant. Any reuse of third-party software or cited material is subject to the original terms. No external publication or peer review is implied.
