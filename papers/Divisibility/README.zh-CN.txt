素数距离循环图：长步长整除顶点数时的完整分类
私下复核稿 · 未投稿

直接阅读：中文完整证明在 proof/Proof.md，英文稿在
manuscript/prime-distance-divisibility.pdf（3 页）。不需要安装 Lean。
同目录的 .tex 文件可以编辑，\AuthorName 和 \AuthorAffiliation 保留为空，
供符合署名条件的作者填写。修改后用 pdfLaTeX 编译两次。文末披露了
AI 参与的工作。题面见 Laison、Starr、Walker，§5.2，猜想 18：
https://arxiv.org/pdf/2106.02177#page=14

结论
  当 2≤k、2k≤n、k 整除 n 时，唯一不能标号的情形是 (n,k)=(6,2)。
  等价地，对所有整数 h,k≥2，令 n=hk。能够给循环群 Z/nZ 上的顶点
  赋互不相同的整数，使步长 1 和 k 的每条边的绝对差均为素数，当且
  仅当 (h,k)≠(3,2)。允许负数和空隙，非边没有限制。

  注意两种记法：(h,k)=(3,2) 指 3 行、每行 2 列，总共 6 个顶点，
  并不是所有 6 点图都不行。例如 (n,k)=(6,3) 可行。

与原文的关系
  按上面所引论文的 arXiv 版本编号，命题 26 给出 n 偶、k 奇的情形，
  定理 27 给出 n>7、k=3，定理 28 给出 k=n/2 且 k 为偶数。因此
  h=2 等情形已有结论。猜想 18 明列异常项 (n,k)=(6,2)，原文并说明
  已核验 n≤14。这里给出整个整除族的自足证明，不主张优先权、最优
  边差或全族统一边差上界，也不声称解决了猜想 18 的非整除情形。

思路
  • 正例从五个初始数列出发。前四个可保留首尾两行，中间插入所有项
    加 19 的原数列，每次增加两行。第五个只处理 h=3 的偶数列起点。
    沿列方向增加偶数列即可得到任意目标宽度。第 1 页示范了 h=3 时
    如何跳过不能用的两列起点，从四列扩成六列。
  • 六点反证先用奇偶性把三对标签迫成 {x,y}、{x−2,x+2}、{y−2,y+2}。
    令 d=x−y，则 |d−4| 到 |d+4| 步长 2 的五个绝对差都得是素数。
    注意 |d| 来自异对边 (x+2,y+2)，不是来自非边 (x,y)。
    五数中要么有 1，要么有大于 3 的 3 倍数。反证不依赖有限搜索。

生成和校验（可选；在解压后的 PrimeDistanceDivisibility 目录中）
  sha256sum -c SHA256SUMS
  python3 -B proof/verify.py
  python3 -B proof/generate.py 3 6
  python3 -B proof/generate.py 3 6 8
  (cd proof && python3 -B crosscheck.py)

  Python 3.8+，只用标准库。请不要启用 -O。生成器请按 h,k 而非 n,k
  传参，输出按顶点顺序排列的全部标签并检查所有原图边。加一个从 0
  开始的下标可只计算单点，例中顶点 8 的标签为 27。输入 3 2 则提示
  不存在标号。examples/labels.txt 有九组示例。

  原程序核对 2≤h,k≤40 的 1,520 组正例、1,341,510 个循环步差及六点
  图的全部 64 种奇偶配置。crosscheck.py 比较中文稿、Lean、Python
  三份初始数据并核对原始七模块日志 proof/replay.log。两项实测输出在
  examples/checks.txt 和 examples/crosscheck.txt。有限测试不替代证明。

形式核验（可选）
  DVCore、DVPositive 证明行扩张与正例，CTGrid、CTNormalize、CTTransfer
  提供列扩张。DVNoSix 排除所有六点整数单射。DVMain 中 classification、
  integer_parameters、by_divisibility 分别给出自然数参数、整数参数和
  直接以 n,k 表述的定理。另加 DVAudit，在原坐标核查参数、无向边两种
  方向、充要条件和负例量词。

  实测 Lean 4.36.0、Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。
  7 个原证明模块和 1 个题面核对模块从空目录编译，逐个通过官方
  leanchecker 重放。23 条报告仅使用 propext、Classical.choice、
  Quot.sound。见 proof/verification.txt。未重编或逐项重放上游 Mathlib。
  不含工具链、依赖缓存及编译件。

  有同版本 Lean 和带 Git 记录的已编译依赖时，确保 lean 在 PATH 中：
  python3 -B proof/replay.py --packages /absolute/path/to/.lake/packages

  也可在已安装 elan、Git、Python 的联网环境按锁文件获取依赖：
  cd proof
  lake exe cache get Mathlib.Data.Nat.Prime.Basic Mathlib.Tactic.SplitIfs Mathlib.Data.ZMod.Basic Mathlib.Data.Finset.Max Mathlib.Data.Nat.Prime.Infinite
  python3 -B replay.py

  第一种方式已实测。第二种方式需要能从上游取得缺少的工具和缓存。
