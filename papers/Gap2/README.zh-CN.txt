成对循环图的素数距离标号｜偶数 k≥4，n=2k+2
私下复核稿 · 未投稿

先读 Proof.md（中文全文）或 manuscript/prime-distance-pairs.pdf（英文四页）。
无需安装 Lean。两者都含完整参数构造和 33 行下界核查表。英文 .tex 开头
的 \AuthorName 和 \AuthorAffiliation 留空，供符合署名条件的作者填写；
修改后用 pdfLaTeX 编译两次。文末说明 AI 参与的工作。
原题：https://arxiv.org/pdf/2106.02177#page=15
这是 Laison、Starr、Walker 猜想 18 的一个无限子族。原猜想关注标号能否
存在，本稿多问了一步：能否把所有边的素数差限制在同一个常数以内？
不主张已解决一般情形或拥有优先权。

结论
  • 对每个偶数 k≥4，n=2k+2，存在一组互异整数标号，使步长 1 和 k 的
    每条循环边的绝对差均为不超过 19 的素数。非边不作限制。
  • 恰好只有 k=4（十个顶点）不能把上界降到 17。18 不是素数，所以
    19 是整个子族最小的统一上界。下界允许负数和任意空隙。
  • 对所有偶数 k≥6，同一个公式都能保证上界 17。这不等于说其中每个 k
    都非用 17 不可，也不是在最小化最大标签或标签跨度。

构造与例子
  相差 k+1 的两点组成一组。组与组围成奇圈，相邻组之间有四条边。
  给每组分配两个标签，只需核对全局不重号及相邻组的四个交叉差。
  examples/labels.txt 依原顶点次序列出了 k=4,6,8,10,12,14 的具体标号。
  例如 k=4 可用 0 5 18 15 13 24 11 22 20 17。

独立核对（在解压后的 PrimeDistancePairs 目录中，可选）
  sha256sum -c SHA256SUMS
  python3 -B verify.py
  python3 -B examples/generate.py
  python3 -B examples/generate.py 8
  python3 -B examples/generate.py 10000000000000000000000 123456789

  Python 3.9+，仅用标准库。verify.py 复算中文表及第二套逐组闭环穷举，
  并测试原始循环边。generate.py 无参数时不预设标签上限，直接从正整数
  中计算共同邻居并核对英文表；另查 300 个偶数参数下的接缝。结果见
  examples/checks.txt。传入 k 输出整列；再传入顶点下标则只算一个标签，
  最后一个示例的结果为 864197516。有限抽检不替代全称构造。

  十点图的排除证书：最小标签平移到零，其两侧共有 105 种无序分组，
  只有 33 种可放置与零同组的另一标签。再选下一组，共得 219 种可能。
  即使放宽一部分不重号要求，也只有 185 种剩零个可用标签、34 种剩一个，
  都不够放入末组。Lean 另从两端交替扩张并证明搜索完备，不依赖 Python。

形式核验和重放（可选）
  lean/PairsMain.lean 的 PairCycle.seventeen_iff、all_even、optimal 分别
  对应 17 可用的充要条件、19 构造和统一最优。PairsAudit.lean 以原始
  ZMod (2*k+2) → ℤ 单射、两种步长及素数谓词另核六条陈述，还核对
  无向边四种方向和十点图的精确最优值。

  本次用 Lean 4.36.0、Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
  和锁文件指定的依赖缓存，在空目录编译 6 个证明模块和 1 个核对模块。
  官方 leanchecker 全部通过，17 项公理报告只含 propext、Classical.choice、
  Quot.sound，见 lean/verification.txt。未逐模块重编或重放上游 Mathlib。
  包内不含工具链、上游依赖缓存及项目编译件。

  已备好同版本 Lean 和带 Git 记录的已编译依赖时，确保 lean 在 PATH 中：
  python3 -B lean/replay.py --packages /absolute/path/to/.lake/packages

  也可在装有 elan、Git、Python 的联网环境中按所附版本锁取得依赖：
  cd lean
  lake exe cache get Mathlib.Data.Nat.Prime.Basic Mathlib.Tactic.SplitIfs Mathlib.Data.ZMod.Basic Mathlib.Data.Finset.Max
  python3 -B replay.py

  第一种方式已实测。第二种需要从上游下载缺少的工具和缓存。
