# Verification note and provenance

The [paper](manuscript/width-three.pdf) and [full Chinese proof](Proof.md) treat the original circulant with order 3h and step 3t under every hypothesis of Theorem 1. The label function is a single integer injection for both signs of each step. No nonedge constraint or optimality claim is intended. In particular, this volume establishes an entry at width three, not a wider transfer theorem or the whole of Conjecture 18.

## Inputs and locks

- The original handoff, PrimeDistance-Width3-Odd-Noncoprime-Proof-Lean-20261213.zip, is 90,704 bytes with SHA-256 `8971b609e7153341f12c530c3148278a3979e78aa24e5b25ee1447ffdd75acfd`. The received bytes matched the source workspace copy. All 48 members passed CRC; all 47 payloads matched the original SHA-256 file. The entire input is retained at file level: its manifest is history/original.sha256, its README is history/README-original.md, and its logs are under history/. Other paths are unchanged. A second copy of the original verify.log is deliberately kept at top level for the exact check_vectors.py entry point. The top-level SHA256SUMS describes the portable edition.
- The 23 inherited modules were also compared directly to PrimeDistance-Double-Even-Inverse-Proof-Lean-20261213.zip, SHA-256 `e8e1e224074b80727a6499004e814bbaf35b2d48904397dd22b1ff9c94da89c9`. In the lean directory, audit_reuse.py compares the 23 files against baseline.sha256 and reconstructs the 20 proof specializations in W3Lift.lean by explicit substitutions. This is a provenance check, not a claim that the old inverse theorem applies.
- Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The exact nine revisions are in lean/lake-manifest.json (SHA-256 `d1f85ab9813c71c0dd8f0ce662cbd9cc46ad473281c97074123dc95d8fbddd7a`). Prebuilt external library files were reused; no compiled files of this project were reused. Git commits are checked, not a new build of the third-party ecosystem.

## Evidence, not assumptions

The earlier stage and Lake build logs are preserved. That earlier invocation checked the four added modules with leanchecker and is not counted as a full independent replay. The delivered replay.py instead stages an empty directory and compiles 27 project modules from source. Every module is followed by its own invocation of the official leanchecker. The three audit files are commands only, not additional proof modules.

- W3Arithmetic gives the width-three arithmetic and chart. W3Lift replaces the inverse-related arithmetic hypotheses in the rectangular argument. W3Result proves the two general statements; W3Examples proves four instances from literal vectors. The transitive source closure of W3Result has 25 modules; including W3Examples and its example dependencies gives 27.
- See records/clean.log for the independent 27/27 checks, the original Audit.lean commands, Reach.lean dependency report and checks/RawTypes.lean ascriptions. Each of 258 public lemmas or theorems has a distinct axiom report (five in underlying modules, 22 in Audit and 231 in RawTypes). The three private helper theorems are covered by module replay, not counted separately. Every report uses at most propext, Classical.choice and Quot.sound. No native decision shortcut or placeholder is used.
- WidthThree.pd and WidthThree.signed both take OddHeight.WideForms. No axiom report discharges that parameter. The full matching interface is justified in the paper via [Green and Tao, Corollary 1.7, p. 1763](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n3-p08-p.pdf#page=13). All forms generated here have z = 0. For the red-edge positions see [Laison, Starr and Walker, Theorem 16, Cases 2 and 6, pp. 13–14](https://arxiv.org/pdf/2106.02177#page=13).
- The project-only declaration traversal for WidthThree.signed finds 1,353 declarations and confirms presence of the new arithmetic and WideForms, without DoubleEven.Hyp, DoubleEven.of_hyp, DoubleEven.double_even or DoubleEven.double_even_signed. Each finite statement has 20 reachable project declarations and uses neither the old inverse result nor WideForms. This is additional dependency information, not the proof itself.
- The two Python diagnostic logs and the independent sieve output were reproduced byte for byte. Up to h = 151 there are 731 valid pairs; up to h = 301 there are 3,534, with 4,464,096 positive-step checks, 3,755,236 forms and 1,874,084 blocks. These counts refer to structural diagnostics. Only four complete numerical vectors are asserted in the new example module.

## Running locally

From the unpacked root, use Python 3.10+ without optimization: `python3 -B checks/check.py` for offline evidence checks. This does not invoke Lean. To generate a labeling run `python3 -B verify.py --construct 21 8`. To repeat the diagnostic transcripts use `python3 -B verify.py 151 --vectors` and `python3 -B verify.py 301`.

The independent sieve is run by `python3 -B check_vectors.py`.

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
