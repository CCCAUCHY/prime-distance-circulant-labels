素数距离标号：双层圈构造及其偶数列推论
私下复核稿 · 未投稿

直接阅读：中文完整证明在 proof/Proof.md，英文稿在
manuscript/prime-distance-double-ring.pdf（3 页）。无需安装 Lean。
同目录的 .tex 文件可以编辑，\AuthorName 和 \AuthorAffiliation 保留为空，
供符合署名条件的作者填写。修改后用 pdfLaTeX 编译两次。文末披露了
AI 参与的工作。题面见 Laison、Starr、Walker，§5.2，猜想 18：
https://arxiv.org/pdf/2106.02177#page=14

结论和范围
  PD(n,k) 表示给循环群 Z/nZ 的顶点赋互不相同的整数，使步长 1、k
  的每条边的绝对差都是素数。非边不限。

  两列起点：任意奇数 h≥7 都有 PD(2h,h−3)，且所需边差不超过 23。
  写成 h=2t+3 就是对每个 t≥2 构造 PD(4t+6,2t)。

  偶数列：对每个偶数 r≥2、每个整数 t≥2，均有 PD((2t+3)r,tr)。
  23 只是两列起点的上界，没证明是最优值，也没推给整个偶数列族。
  本文不处理奇数列，不主张完整解决猜想 18 或享有研究优先权。

构造要点
  1. 对原顶点 x 同时取模 h 和模 2。h 是奇数，因此在两层中每个位置
     恰好出现一次。步长 1 跨层前进一步，步长 h−3 在同层后退三步。
     这个变换不需要 3 和 h 互素。
  2. 以 h=7、9、11 的三对向量为起点。两层同步保留首尾各三项，
     中间插入整层加 17 的平移副本，每次长度增加 6，覆盖所有奇数 h≥7。
     英文第 2 页的 J 对应中文证明里的 LR，列出四个新增的跨层接缝差。
  3. 拉回原顶点顺序后，连续两个标签排成一行。注意这一行并不是
     两层中同一位置的两个数。选大于最大标签的素数 p，每行先逐层
     上升，再逐层下降，即可增至任意偶数列，p 可随初始标号而变。

生成和校验（可选；在解压后的 PrimeDistanceDoubleRing 目录中）
  sha256sum -c SHA256SUMS
  python3 -B proof/verify.py
  python3 -B proof/generate.py 2 2
  python3 -B proof/generate.py 4 2
  python3 -B proof/generate.py 4 2 9

  Python 3.8+，仅用标准库。生成器按 r,t 传参，输出按顶点顺序排列的
  完整标号并检查原图全部边。末尾可加顶点编号（从 0 开始）只计算单点。
  末条命令应输出 30，对应英文第 3 页。examples/labels.txt 有六组示例。

  proof/verify.py 核查中文稿内 21 行向量和差值表，另核 t=2…301 及
  100000 的两列起点。对 1,000 组偶数列参数检查 1,176,000 个顶点及
  2,352,000 个原循环步差，见 examples/checks.txt。有限测试不替代证明。

形式核验（可选）
  proof/ 下的 DRCore 证明双层同步延长，DRSeeds 在内核中核查三对
  种子并归纳到所有奇数长度。DRMain 的 DoubleRing.entrance23、
  DoubleRing.entrance 和 DoubleRing.even_columns 给出原坐标结论。
  CTGrid、CTNormalize、CTTransfer 为复用的扩列定理，已随包提供。
  另附 DRAudit，直接在 ZMod 上核查边差上界、按奇数 h 表述的等价
  入口、偶数 r 的原步长结论及无向边两种方向。

  实测 Lean 4.36.0、Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。
  6 个原证明模块和 1 个题面核对模块从空目录编译，逐个通过官方
  leanchecker 重放。16 条报告仅使用 propext、Classical.choice、
  Quot.sound。见 proof/verification.txt。未重编或逐项重放上游 Mathlib。
  不含工具链、依赖缓存及编译件。

  有同版本 Lean 和带 Git 记录的已编译依赖时，确保 lean 在 PATH 中：
  python3 -B proof/replay.py --packages /absolute/path/to/.lake/packages

  也可在已安装 elan、Git、Python 的联网环境按锁文件获取依赖：
  cd proof
  lake exe cache get Mathlib.Data.Nat.Prime.Basic Mathlib.Tactic.SplitIfs Mathlib.Data.ZMod.Basic Mathlib.Data.Finset.Max Mathlib.Data.Nat.Prime.Infinite
  python3 -B replay.py

  第一种方式已实测。第二种方式需要能从上游取得缺少的工具和缓存。
