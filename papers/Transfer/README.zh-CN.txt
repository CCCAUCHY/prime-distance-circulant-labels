素数距离标号的列数传递定理
私下复核稿 · 未投稿

直接阅读：中文完整证明在 proof/Proof.md，英文稿在
manuscript/prime-distance-column-transfer.pdf（4 页）。无需安装 Lean。
同目录的 .tex 文件可以编辑，\AuthorName 和 \AuthorAffiliation 保留为空，
供符合署名条件的作者填写。修改后用 pdfLaTeX 编译两次。文末披露了
AI 参与的工作。题面见 Laison、Starr、Walker，§5.2，猜想 18：
https://arxiv.org/pdf/2106.02177#page=14

结论和范围
  PD(n,k) 表示给循环群 Z/nZ 的顶点赋互不相同的整数，使步长 1、k
  所有边的绝对差都是素数，非边不限。

  1. 一般传递。给定自然数 h,t,c,u，满足 1≤t、2t≤h、c≥2。只要
     PD(hc,tc) 成立，PD(h(c+2u),t(c+2u)) 也成立。可从任意合法整数
     标号出发，允许负数和空隙。每次增加偶数列，不能用它从两列推到
     三列，也不能从一列出发。

  2. 两个独立起点。取 h=2t+1，分别构造两列和三列的初始标号，即可
     覆盖任意两个整数 r,t≥2：PD((2t+1)r,tr)。这里 r 可奇可偶。
     等价的参数条件是 d=n−2k≥2、d 整除 k、k/d≥2。这三条描述的是
     本族的范围，不是任意循环图可标号的充要条件。

  这不是猜想 18 的完整解答。构造用的素数 p 可随初始标号的跨度而变，
  不主张所有参数共用一个绝对边差界，也不主张最优性或首创性。

为什么能扩列
  先按原顶点顺序每 c 个标签排成一行，全部减去最小值。取大于原跨度
  的素数 p。以加两列为例，每行开头的 X,Y 变成 X,X+p,Y+p,Y，后面的
  各项原样照抄。行首行尾不变，换行边不变；纵向边的两端在相同的列，
  平移会抵消。新标签除以 p 的余数标明旧标签，商标明层数，不会重号。
  注意英文稿第 3 页的“配对”不是此处的行：先把各对的第一项全部写出，
  再接所有第二项，最后按原顺序每两个标签划为一行。

生成和校验（可选；在解压后的 PrimeDistanceColumnTransfer 目录中）
  sha256sum -c SHA256SUMS
  python3 -B proof/verify.py
  python3 -B proof/generate.py family 4 2
  python3 -B proof/generate.py family 5 2
  python3 -B proof/generate.py widen 2 1 2 1 -31 -29 -26 -24

  Python 3.8+，仅用标准库。family 后面填 r,t。widen 后面依次填
  h,t,c,u 及 hc 个原标号，生成器先校验输入，输出按新顶点原顺序排列。
  末条命令对应英文稿第 2 页的例子，输出 0 11 13 2 5 16 18 7。
  examples/labels.txt 有六个双参数例子和两次连续扩列的输入输出。

  examples/checks.txt 是校验记录。程序比较逐次插列与直接公式，另验
  负数、2t=h、u=0、重复扩列等情形。r=2…38、t=2…33 共 1,184 组，
  原坐标下检查 852,480 个顶点、1,704,960 个循环步差。有限测试不代替证明。

形式核验（可选）
  proof/ 下的 CTGrid、CTNormalize、CTTransfer 三个 Lean 模块证明一般
  传递；CTPair 和 CTTriple 分别证明两列和三列起点；CTMain 汇总全称结论
  及参数等价。另加 CTAudit，直接核对 ZMod 坐标、任意旧标号输入、
  两个步长及无向边、参数等价和整除条件下的推论。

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
