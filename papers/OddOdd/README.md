# Prime distance labelings at odd orders and odd steps

**奇数阶、奇步长。** 若 n、k 都是奇数，k ≥ 3、n ≥ 2k + 3，则存在同一个从模 n 剩余类到整数的单射，使循环步长 ±1、±k 的边差绝对值均为素数。无互素条件，不限制非边。**不包含奇阶偶步长的一般情形。**

- [中文完整证明](chinese/odd-order-odd-step.md) · [English paper](manuscript/prime-distance-odd-odd.pdf) · [Editable TeX](manuscript/prime-distance-odd-odd.tex)
- [Lean 原坐标结论](lean/OOResult.lean) · [解析前提](lean/OHInput.lean) · [重放日志](records/clean.log)
- [15 份种子](supplements/seeds.json) · [156 份有限见证](supplements/witnesses.json) · [唯一修改](provenance/only-edit.patch)

**证明边界。** 纸面以 Green–Tao 已发表的推论 1.7 为依据，不假定未证的素数猜想。Lean 中唯一外部数学输入是显式的 `OddHeight.WideForms` 参数，未将其设为新公理，也没有声称内核重证了 Green–Tao。无需 DHL。原包独立编译时缺一个 import；本卷仅补 `import OHSmall`，所有数学定义、声明和证明体均未修改。下方的 `python3 -B checks/run.py` 使用标准库核对原件、有限证书与重放记录，**不代替**下方真正的 Lean 重放。

## Result and formal boundary

For odd n and odd k with k ≥ 3 and n ≥ 2k + 3, one injection from
Z/nZ into the integers makes every absolute difference at cyclic
steps ±1 and ±k prime. Neither coprimality nor a condition on nonedges
is imposed. This is a positive subcase of Laison–Starr–Walker
Conjecture 18, **not the whole conjecture**. No optimality claim is made.

The original statements are `OddOdd.raw` and `OddOdd.signed`.
The latter explicitly checks both directions with the same injection;
the former uses [ColumnTransfer.PD](lean/CTGrid.lean). Their sole external
mathematical premise is the graph-independent prime-forms statement
`OddHeight.WideForms`. Paper §§8–9 derive it from the published
[Green–Tao Corollary 1.7, p. 1763](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n3-p08-p.pdf#page=13).
The application has complexity at most one. The Lean files **do not**
formalize that analytic theorem. A premise in a declaration type will
not appear as an extra logical axiom in Lean's axiom list.

The 31 project modules are 22 inherited modules and nine from the
odd-order construction. The [display-only audit](checks/Declarations.lean)
imports the compiled theorem and prints types, definitions and axiom
dependencies. It adds no definitions or theorems, and is not counted
as a 32nd proof module. The recorded run used four workers in a new
directory. It checked each project module by the official Lean checker
and collected 167 declaration reports (67 in source and 100 additional),
allowing only propext, Classical.choice and Quot.sound. Pinned external
library objects are inputs, not a fresh proof of Mathlib.

## How to verify

Reading the PDF, proof and transcript does not require a local Lean
installation. Git alone does **not** rebuild the proof. This is a source
distribution: dependencies are locked, not bundled as multi-gigabyte
compiled binaries. Use Python 3.10 or later with assertions enabled.
Start at the root of the unzipped directory.

```sh
sha256sum -c --quiet SHA256SUMS
python3 -B checks/run.py
```

The first command uses GNU coreutils. The Python check also checks the
manifest and compares the recovered baseline, the 15 words and their
first extensions, and the 156 small lattice records (32 noncoprime)
with the formal data. The finite checks are not extrapolations to the
infinite range. The Lean modules contain the extension and lattice proofs.

For a fresh Lean check on Linux, use Git, Python, and either Elan or Lean
4.36.0 with Lake and leanchecker on PATH. The release used Lean commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Use the committed Lake lock;
do not update it. To prepare only the required import closure with network
access to the public upstreams:

```sh
cd lean
lake exe cache get Mathlib.Data.Nat.Prime.Basic Mathlib.Data.ZMod.Basic Mathlib.Tactic.SplitIfs Mathlib.Data.Finset.Max Mathlib.Data.Nat.Prime.Infinite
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
`PASS: clean compilation and official leanchecker replay of 31 modules.`

The Lake project key `primeDistanceEvenTwo` is inherited from the
original manifest. The proof root is `OOResult`, not an even-order
theorem. A parallel run can print modules in a different order.
Do not overwrite the supplied transcript if you wish to compare hashes.

## Recovered source and the one build repair

The [recovery snapshot](provenance/PrimeDistance-OddOdd-Recovered-Sources-20261213.zip)
contains exactly the original 31 Lean modules, original manifest and
toolchain, existing finite data and earlier working notes, scripts and logs.
Those logs are historical and **not** the final verification. The archive
SHA-256 is `b579ba9803e24e65b0ceae9e9c98cb53df6ff2362fd5bea1a8e70e8b3eb45f2e`.
The recovered files came from a partially completed clean build. The
unchanged replay in isolation reported
[an unknown identifier](records/initial-import-error.txt) at the
first use of `Witness` in `OOWitness.lean`. This is a dependency error:
the original imports do not expose the existing abbreviation
`OddHeight.Witness` defined in `OHSmall.lean`.

Use this distribution's top-level `replay.py`, not the historical script.
The [single-line patch](provenance/only-edit.patch) imports that existing
module. No proof body or mathematical statement changed. Thirty source
files match byte-for-byte. The remaining one is checked against the
original after accounting for this single import; the locks match
byte-for-byte. For the run's actual Lean input digests, see the start of
`records/clean.log`. The two JSON manifests under `provenance` describe
**pre-repair** hashes. The project-level SHA256SUMS covers the repaired
edition. The recovery snapshot is for provenance and requires no separate
download.

## Paper and provenance

Run pdfLaTeX twice in `manuscript/` on `prime-distance-odd-odd.tex`
using a standard TeX Live installation. The byline and affiliation
macros are blank. Rebuilt PDF metadata can differ. No human reviewer or
author is claimed. OpenAI Codex produced the mathematical construction
and its nine odd-order files; prior proof components were produced using
Codex and OpenAI Dot. Dot recovered the sources, repaired the import,
performed the independent replay, assembled checks and prepared the two
texts. This package is a private research record, not a publication.
