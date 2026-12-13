循环图的素数差标号：步长 1、6 的最优统一上界
私下复核稿 · 未投稿

先读 Proof.zh-CN.md（中文全文）或 manuscript/prime-distance-six.pdf（英文四页）。
阅读无需安装 Lean。英文 .tex 文件开头的 \AuthorName 与 \AuthorAffiliation
留空，供符合署名条件的作者填写。修改后用 pdfLaTeX 编译两次。文末说明了 AI
参与的工作。本包只讨论 Laison、Starr、Walker 猜想 18 中的固定步长 k=6，
不宣称一般情形或优先权。题面：https://arxiv.org/pdf/2106.02177#page=15

结论
  每个 n≥14 都有一组互异整数标号，循环步长 1 和 6 的边，其绝对差均为
  不超过 17 的素数。非边没有限制。14、18 直接给出标号；其余长度由 12 个
  初始例子不断增加 12 个顶点得到。中间一段统一加 17，再把原来首尾各六项
  分别接回两端，所有新接缝都有明确的素数差。

  17 是所有 n≥14 共用的最小上界，因为单是 n=14 就不能把所有边差压到
  17 以下，即便容许负数、任意空隙和任意大的标签。这不是说每个 n 都必需
  17，也不主张最大标签或整组标签的跨度最小。

独立核对（在解压后的 PrimeDistanceSix 目录中）
  sha256sum -c SHA256SUMS
  python3 -B examples/verify.py
  python3 -B examples/check_tables.py
  python3 -B examples/verify.py 2026

  Python 3.9+，仅用标准库。前三条分别校验文件、检查全部种子与 n=14 下界
  并测试 n=14 至 500、复核中英文证明所用小表的算术和中文/Lean/Python
  的种子一致性。输出见 examples/checks.txt。末条示范如何按顶点顺序输出
  已核对的 2026 个标号，可把 2026 换成任意 n≥14。

形式证明
  lean/Six.lean 的 Six.prime_distance_six 给出全称构造；SixSharp.lean 的
  Six.no_small 和 Six.optimal 证明下界及最优性。SixAudit.lean 独立展开原始
  量词，另核对无向边的四种方向。下界有三种核对：纸面以奇偶性归结到六行表；
  Lean 证明从两端交替枚举的完备性后由内核计算；Python 另从一端逐对闭环。
  Lean 不以 Python 输出为假设，有限测试也不替代全称证明。

  本次使用 Lean 4.36.0、Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
  及锁文件指定的依赖缓存。从空目录编译 6 个证明模块和 1 个题面核对模块，
  全部经过官方 leanchecker。11 项公理报告只含 propext、Classical.choice、
  Quot.sound。记录在 lean/verification.txt。未重编或逐个重放整个 Mathlib。
  压缩包不含工具链、上游缓存或本项目编译件。

重放（可选）
  若已备好同版本 Lean 和带 Git 记录的已编译依赖，确保 lean 在 PATH 下：
  python3 -B lean/replay.py --packages /absolute/path/to/.lake/packages

  也可在装有 elan、Git 和 Python 的联网环境中，按所附版本锁取得依赖：
  cd lean
  lake exe cache get Mathlib.Data.Nat.Prime.Basic Mathlib.Tactic.SplitIfs Mathlib.Data.ZMod.Basic Mathlib.Data.Finset.Max
  python3 -B replay.py

  第一种方式已经实测。第二种需要从上游下载缺少的工具及缓存。
