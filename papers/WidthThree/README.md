# 奇数阶非互素循环图：宽三分册

[英文论文 PDF，14 页](manuscript/width-three.pdf) · [可编辑 TeX](manuscript/width-three.tex) · [中文完整证明](Proof.md) · [算术要点](Core.md) · [英文核验说明](VERIFICATION.md)

## 范围与输入

**恰好是以下宽三入口**：h 奇、t 偶、t ≥ 8、h ≥ 2t + 5、gcd(h,t) = 1，且 t 不整除 h−1，也不整除 h+1。令 n = 3h、a = 3t。存在同一个从 ZMod n 到整数的单射，对所有顶点沿 ±1、±a 的四种循环步长，标号差的绝对值都是素数。非边不限。

长步 a 与 n 的最大公因数是 3，不能把 a 当成单位取逆。顶点 3i+2 的正单位步必须接 3(i+1)。本文保留这条接缝；不在本工程内主张已联编任意奇宽或整条猜想。四个示例的跨度、最大差均为构造值，不是最优界。

- 纸面证明以 Green–Tao《Linear equations in primes》推论 1.7 为数论依据。英文第 11–12 节给出有限型、局部条件、复杂度至多 1 与增长盒；无需 DHL 或指定间距素数对。
- Lean 的 `WidthThree.pd` 与 `WidthThree.signed` 均有一个外部数学输入 `OddHeight.WideForms`。它是普通命题参数，不是新增公理；工程未形式化 Green–Tao 定理本身。不存在用上一分册的互逆结论偷换本题的情况。
- 四个**无任何外部数论输入**的 Lean 实例按原坐标是 (63,24)、(81,24)、(81,30)、(111,48)。原始向量及试除证明见 [W3Examples](lean/W3Examples.lean)。独立筛法校验共 1,344 条有向边，含两种回绕。

## 核验凭据

| 文件 | 要点 |
|---|---|
| [本次干净重放](records/clean.log) | 27 个工程模块逐一编译、逐一官方 leanchecker；258 个不同公开定理的公理记录，仅出现三项标准公理的子集。 |
| [独立原始类型检查](checks/RawTypes.lean) | 对正步、四方向两个一般定理，以及四个独立实例做完整类型断言。 |
| [依赖扫描](lean/Reach.lean) | 检查 signed 的 1,353 个可达工程声明，不依赖旧互逆假设和旧结论；四个实例各自只达 20 个工程声明且不依赖 WideForms。不是用模块导入列表替代证明体扫描。 |
| [原始构建](history/replay.log) | 原来只对 4 个新模块做官方重放。历史证据和本次 27/27 验收分开，不重复计数。 |
| [结构诊断](records/extended.log) · [完整向量](records/verify.log) · [筛法核对](records/sieve.log) | h ≤ 301 的 3,534 组为结构诊断；其中 2,994 组为轮廓 I、540 组为轮廓 II。实际完整求标号为四组。 |
| [离线检查](checks/check.py) | 不导入生成器，独立复算参数数量、原向量四方向的素数差及论文表格，并核验历史 47 项与本次包内散列。 |

## 怎样使用

仅阅读不需要 Lean、Python 或 Git。只装了 Git 也可以解压查看 PDF、源码和日志；以下复算需另装相应工具。先在未改动的解压根目录检查，勿用 Python 的 `-O` 模式。

```sh
python3 -B checks/check.py
python3 -B verify.py --construct 27 10
python3 -B verify.py 151 --vectors
python3 -B verify.py 301
python3 -B check_vectors.py
```

Python 3.10+ 标准库即可。可另用 `sha256sum -c SHA256SUMS`；历史目录中的 original.sha256 指向原始输入布局，不能替代顶层清单。

**真正重放 Lean** 最方便的环境是 Linux，需 Git、Python、可用的 Lean 4.36.0（含 Lake、leanchecker）与锁定的依赖。工具链和第三方缓存不随包分发。若没有本地依赖，可先在配置好 elan 的环境中按锁取得（需联网）：

```sh
cd lean
lake exe cache get Mathlib.Data.ZMod.Basic Mathlib.Data.Nat.Prime.Basic Mathlib.Tactic.SplitIfs
cd ..
python3 -B -u replay.py
```

若已备好完全一致的依赖，可直接使用已实测的离线方式，PATH 要能找到固定版 Lean。把示例路径换成依赖仓库的共同上级路径；输出目录必须不存在。

```sh
python3 -B -u replay.py --packages /path/to/project/.lake/packages --work ../fresh-width-three
```

本次重放复用了九个锁定依赖的既有缓存，**没有复用本工程任何编译物**。脚本新建空目录并校验依赖提交、源文件散列和无旧工程对象，逐模块生成 .olean，每个模块单独运行同一工具链的官方 leanchecker。然后依次运行三份验收文件，核对实际公理逐项不超出 propext、Classical.choice、Quot.sound。这不是对整个 Mathlib 的全量重建。卷内保留原 `lean/replay.sh`，那是历史 Lake 路线，不能代替新增的原始类型审计。

## 来源、署名和编辑

基础图论、整数高度和通用见证接口由上一分册按字节复用，23 个原始模块及 20 段切换算术前提后的证明均可由 `cd lean && python3 -B audit_reuse.py` 复查。原交接包的文件和清单均保留，映射见英文说明；顶层 verify.log 是原文件，供原 check_vectors.py 读取。

在 TeX 顶部的 `AuthorName`、`AuthorAffiliation` 两个空变量中填入实际署名及单位，用 pdfLaTeX 编译两次。文末列出 AI 参与、原文编号与页码。使用者应自行审阅、确认作者责任和发布权限。本件为私人研究资料，不主张首创或已发表；未随包附带第三方库、出版社 PDF、账户数据或访问凭据。
