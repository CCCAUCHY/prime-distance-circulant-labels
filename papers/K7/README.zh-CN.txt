奇数阶循环图的素数距离标号：步长 1、7
私下复核稿 · 未投稿

无需安装 Lean 即可阅读。Proof.zh-CN.md 是中文全文，含完整构造和下界；
manuscript/prime-distance-seven.pdf 是三页英文稿。配套 .tex 开头预留
\AuthorName 和 \AuthorAffiliation 两个空变量，供符合署名条件的作者填写。
修改后用 pdfLaTeX 编译两次。文末说明 AI 参与的工作。本文只处理
Laison、Starr、Walker 猜想 18 中 k=7 的剩余奇数分支，不主张一般情形
或优先权。题面：https://arxiv.org/pdf/2106.02177#page=15

结论
  对任意奇数 n≥17，都能给每个顶点分配互不相同的整数，使步长 1、7 的
  全部循环边的绝对差均为不超过 17 的素数。非边不限。n=21 直接给出，
  其余用七组初始标号，每次增加 14 个顶点。中文第 3 节可直接算单个标签。

  17 是这些奇数阶共用的最小上界。仅 n=483 就足以说明：若边差都是更小
  的素数，则每条边至多相差 13，任意两点又只需走至多 37 步，因此所有
  标签最多占 13×37+1=482 个不同整数，容不下 483 个顶点。这一矛盾允许
  标签为负、间隔任意。更一般地，对每个奇数 n≥627，该阶本身的最优上界
  都是 17。627 是充分起点，没有证明它最早。也不要求每个小阶都用到 17。

例子和独立核对（在解压后的 PrimeDistanceSeven 目录中）
  无需运行程序即可打开 examples/labels-483.txt。按顶点 0 到 482 排列，
  下标 217、223、224 对应 537、543、554。顶点 224 与前两者相差 17 和 11。

  sha256sum -c SHA256SUMS
  python3 -B examples/verify.py
  python3 -B examples/check_tables.py
  python3 -B examples/verify.py 483
  python3 -B examples/verify.py 999999999999999999999 123456789

  Python 3.9+，仅用标准库。无参数运行会检查全部种子和接缝、比较直接
  公式与逐次扩张、遍历 17 到 999 的每个奇数阶，并独立复算 483 阶直径。
  check_tables.py 核对中英文源稿、Lean、Python 的种子及示例。结果见
  examples/checks.txt。末两条分别输出整列和单个标签，最后一条应得
  299823630。抽测不代替证明。

形式证明和重放（可选）
  lean/Seven.lean 的 Seven.prime_distance_seven 给出全称构造；
  SevenSharp.lean 的 necessary、obstruction、optimal、optimal_large 依次
  证明容量限制、483 阶反例、统一最优和逐阶最优。SevenAudit.lean 另以
  展开的量词、整数单射和素数谓词核对六条题面，含无向边的四种方向。

  本次使用 Lean 4.36.0、Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
  和锁文件指定的依赖缓存。在空目录中编译四个证明模块和一个题面核对模块，
  全部经过官方 leanchecker。13 项公理报告只含 propext、Classical.choice、
  Quot.sound，见 lean/verification.txt。未逐模块重编或重放整个 Mathlib。
  包内不含工具链、上游缓存和编译件。

  若已备好同版本 Lean 和带 Git 记录的已编译依赖，确保 lean 在 PATH 中：
  python3 -B lean/replay.py --packages /absolute/path/to/.lake/packages

  也可在装有 elan、Git 和 Python 的联网环境中，按所附版本锁取得依赖：
  cd lean
  lake exe cache get Mathlib.Data.Nat.Prime.Basic Mathlib.Tactic.SplitIfs Mathlib.Data.ZMod.Basic Mathlib.Data.Finset.Max
  python3 -B replay.py

  第一种方式已实测。第二种需要从上游下载缺少的工具和缓存。
