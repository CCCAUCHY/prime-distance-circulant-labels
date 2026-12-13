循环图的素数距离标号｜n=2k+3，k≥4
私下复核稿 · 未投稿

阅读无需安装 Lean。manuscript/prime-distance-2kplus3.pdf 是三页英文稿。
proof/Upper.md 和 proof/Lower.md 分别是中文构造、中文最优性证明。
英文 .tex 文件开头的 \AuthorName、\AuthorAffiliation 留空，供符合署名
条件的作者填写。修改后用 pdfLaTeX 编译两次。文末说明 AI 参与的工作。

结论
  对每个整数 k≥4（不限奇偶），令 n=2k+3。可以给 n 个顶点标上互不相同
  的整数，使步长 1、k 的每条循环边的绝对差均为不超过 17 的素数。非边
  没有限制。17 是这个子族最小的统一上界，因为 k=5、n=13 已不能再低。
  这不意味着每个 k 都必须用到 17，也不是在最小化最大标签或标签跨度。

  这是 Laison、Starr、Walker 猜想 18 的一个无限子族。原文研究能否标号，
  统一最优上界是附加问题。不主张一般情形或优先权。
  题面：https://arxiv.org/pdf/2106.02177#page=15

证明思路
  • 下标乘 2 把步长 1、k 变为 2、−3。用三个初始例子，每次把中间
    所有数加 13，再接上两头各三个数，可得到所有奇数长度 n≥11。
    13 是平移量，不是最大边差。换回原坐标须取 a(i)=W[(2i) mod n]。
  • 假设十三点图只用更小素数。旋转顶点，把最小标签放到顶点 0，
    再减去该最小标签。这不会遗漏任何负数或带空隙的标号。依次加入与
    已放顶点相邻的新顶点，每次只需在同一个邻点标签加减六个素数所得
    的候选中取值。逐行检查全部 26 条边，到最后一个顶点无解。
  • examples/labels.txt 已按原顶点顺序列出 k=4 至 9 的标号。例如
    k=5 时可用 0 2 19 16 18 7 9 6 3 5 12 14 11。

核对与生成（在解压后的 PrimeDistance2kPlus3 目录中，可选）
  sha256sum -c SHA256SUMS
  python3 -B proof/verify_upper.py
  python3 -B proof/verify_lower.py
  python3 -B proof/verify_tables.py
  python3 -B proof/generate.py 5
  python3 -B proof/generate.py 10000000000000000000000 123456789

  Python 3.9+，只用标准库。三个检查脚本实测输出见 examples/checks.txt。
  第一项检验种子、接缝和原坐标，并测试 k=4 至 404 及 100000；第二项在
  原坐标和变换后坐标用不同顺序独立穷举下界；第三项比对中文表、Lean
  数据、26 条边和 30 个初始分支。generate.py 只给 k 就输出全部标号，
  再给顶点下标则直接计算这一项。最后一个示例应得 1069958838。

形式核验和重放（可选）
  proof/OddUpper.lean 的 TwoThree.upper 证明原题全称构造；OddMain.lean
  的 no_small 和 optimal 证明十三点图下界及全族最优。OddAudit.lean
  另核五条展开量词的陈述，包括两种坐标、无向边四种方向、十三点图
  及统一最优。搜索完备性在 Lean 内证明，内核逐支排除，不依赖 Python。

  实测 Lean 4.36.0、Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
  和锁文件指定的上游缓存。六个原证明模块及一个题面核对模块从空目录
  编译，全部经官方 leanchecker 重放，14 项报告所用公理不超出 propext、
  Classical.choice、Quot.sound。详见 proof/verification.txt。未逐个重编
  或重放上游 Mathlib。包内不含工具链、依赖缓存或编译件。

  已备同版本 Lean 和带 Git 记录的已编译依赖时，确保 lean 在 PATH 中：
  python3 -B proof/replay.py --packages /absolute/path/to/.lake/packages

  也可在装有 elan、Git、Python 的联网环境中按所附版本锁取得依赖：
  cd proof
  lake exe cache get Mathlib.Data.Nat.Prime.Basic Mathlib.Tactic.SplitIfs Mathlib.Data.ZMod.Basic Mathlib.Data.Finset.Max
  python3 -B replay.py

  第一种方式已实测。第二种需要从上游下载缺少的工具和缓存。

