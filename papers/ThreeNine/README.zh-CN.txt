素数距离循环图：覆盖所有列数 r≥2 的 (2t+3)r 族
私下复核稿 · 未投稿

直接阅读：proof/Proof.md 讲三列起点和全列推论，proof/EvenInput.md
讲两列起点。中文证明、数据及依赖模块均随包提供，无需取用旧项目。
英文稿在 manuscript/prime-distance-three-nine.pdf（4 页）。阅读不需要 Lean。
同目录的 .tex 文件可以编辑，\AuthorName 和 \AuthorAffiliation 保留为空，
供符合署名条件的作者填写。修改后用 pdfLaTeX 编译两次。文末披露了
AI 参与的工作。题面见 Laison、Starr、Walker，§5.2，猜想 18：
https://arxiv.org/pdf/2106.02177#page=14

结论和范围
  任意整数 r,t≥2，取 n=(2t+3)r，k=tr，可给 n 个顶点赋互不相同的
  整数，使每条循环步长 1、k 的边的绝对差都为素数。非边不限。
  r 和 t 可各自取奇数或偶数。

  r=3 时所有边差可以不超过 103；r=2 时所有边差可以不超过 23。
  这只是各自的充分上界，不是最优性结论。扩列用到的素数可随初始
  标签的跨度而变，不能把这两个值作为对所有 r,t 都成立的统一界。
  本文证明猜想 18 的一个双参数子族，不主张解决完整猜想或享有优先权。

证明路线
  1. 对奇数 r，先做三列。N=6t+9 为奇数，顶点坐标乘 2 会把步长
     1 和 3t 变成 2 和 −9。因此取循环步长 2、9 的绝对差即可，不用
     假设 3 或 9 可逆。初始长度 21、27、33 各用一个数列，每次
     保留首尾各九项，中间插入原数列逐项加 67 的副本，长度增加 18。
  2. 对偶数 r，先做两列。取 h=2t+3，对原顶点同时取模 h 和模 2，
     得到两层循环标号。跨层前进一步，同层后退三步。用长度 7、9、
     11 的三对初始向量，两层各保留首尾三项，中段加 17，长度增加 6。
  3. 两个起点都先拉回原顶点顺序，再分别按每三项或每两项排成一行。
     逐次增加偶数列，保留行首、行尾；同列的平移量相消。
     英文第 2、3 页的 J、K 分别对应两份中文证明中的 LR 接缝差。
     第 4 页列出所有初始循环差。Start 是每段所列第一个数的下标。

生成和核对（可选；在解压后的 PrimeDistanceThreeNine 目录中）
  sha256sum -c SHA256SUMS
  python3 -B proof/verify.py
  python3 -B proof/generate.py 2 2
  python3 -B proof/generate.py 3 2
  python3 -B proof/generate.py 5 2
  python3 -B proof/generate.py 5 2 11

  Python 3.8+，只用标准库。生成器按 r,t 传参，按原顶点顺序输出标号，
  最小值平移至 0，并检查所有原图边。加一个从 0 开始的顶点编号则只
  计算该点。末条命令输出 103，对应英文第 4 页例子中的顶点 11，这里
  的 103 是顶点标签，不是这条边的差。examples/labels.txt 有九组实例。

  核验脚本复算三列起点的全部数据表，比较延长过程和直接按下标求值，
  检查 t=2…302 及 100000 的三列起点，并对 r,t=2…41 共 1,600 组
  复核 1,582,400 个顶点、3,164,800 个原步差。记录见 examples/checks.txt。
  有限测试不能代替全称证明。

形式核验（可选）
  TNCore、TNSeeds、TNMain 证明三列起点、奇数列及全族结论，主定理是
  ThreeNine.family。DRCore、DRSeeds、DRMain 证明两列起点及偶数列。
  CTGrid、CTNormalize、CTTransfer 给出列数传递定理。另加 TNAudit，
  直接在 ZMod 上复核两个起点的界、奇数列、全列及无向边两个方向。

  实测 Lean 4.36.0、Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。
  9 个原证明模块和 1 个题面核对模块从空目录编译，逐个通过官方
  leanchecker 重放。28 条报告仅使用 propext、Classical.choice、
  Quot.sound。见 proof/verification.txt。未重编或逐项重放上游 Mathlib。
  不含工具链、依赖缓存及编译件。

  有同版本 Lean 和带 Git 记录的已编译依赖时，确保 lean 在 PATH 中：
  python3 -B proof/replay.py --packages /absolute/path/to/.lake/packages

  也可在已安装 elan、Git、Python 的联网环境按锁文件获取依赖：
  cd proof
  lake exe cache get Mathlib.Data.Nat.Prime.Basic Mathlib.Tactic.SplitIfs Mathlib.Data.ZMod.Basic Mathlib.Data.Finset.Max Mathlib.Data.Nat.Prime.Infinite
  python3 -B replay.py

  第一种方式已实测。第二种方式需要能从上游取得缺少的工具和缓存。
