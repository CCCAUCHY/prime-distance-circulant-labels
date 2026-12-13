奇数列的双参数素数距离标号
私下复核稿 · 未投稿

阅读无需安装 Lean。proof/Proof.md 是中文全文。
英文稿 manuscript/prime-distance-odd-columns.pdf 共三页。配套 .tex 开头的 \AuthorName 和
\AuthorAffiliation 留空，供符合署名条件的作者填写。修改后用 pdfLaTeX
编译两次。文末说明 AI 参与的工作。本文只处理 Laison、Starr、Walker
猜想 18 的一个子族，不主张一般情形或优先权。
题面：https://arxiv.org/pdf/2106.02177#page=15

结论
  对任意奇数 r≥3 和任意整数 t≥2，令 n=(2t+1)r、k=tr。可给顶点分配
  互不相同的整数，使所有循环步长 1、k 的边差的绝对值均为素数。非边
  没有限制。两个参数可以独立取值。本稿证明存在性，不主张最优性或对
  所有 r、t 同时有效的绝对边差界。

核心构造
  按原顶点顺序，把 n 个标签排成 2t+1 行、r 列。先用同一张长度 15 的
  初始表构造三列。选一个素数 p>21+13(t−2)，对每行的前两个数 X、Y
  分别加上逐级上升、逐级下降的 p 的倍数，第三个数 Z 保持不动。
  例如从三列扩到五列时，每行 X,Y,Z 变为 X,X+p,Y+p,Y,Z。

  第一项、最后一项不变，因此换行的边可以原样保留。竖向步长 tr 的
  两端总在同一列，平移量相消。除以 p 取余数能认出原标签，取商能认出
  平移层数，因此不重号。固定 t 时同一个 p 可用于所有奇数列，换 t 时
  可以另选。英文稿第 3 页给出 r=5、t=2 的 25 点例子，选 p=23。

核对与生成（在解压后的 PrimeDistanceOddColumns 目录中，可选）
  sha256sum -c SHA256SUMS
  python3 -B proof/verify.py
  python3 -B proof/generate.py 5 2
  python3 -B proof/generate.py 5 2 16

  Python 3.9+，仅用标准库。生成器前两个参数为 r 和 t，默认按原顶点
  顺序输出完整标号；增加下标参数则只算该顶点。末条应输出 40。
  examples/labels.txt 列有四个原坐标实例，examples/checks.txt 为实测记录。
  校验程序比较逐对插列和直接求值两种算法。在 903 组参数上检查
  976,143 个顶点和 1,952,286 次原步长关系，另验若干大参数实例。
  有限测试不替代全称证明。

形式核验和重放（可选）
  proof/RTSeed.lean 证明初始表与延长；RTGrid.lean 还原三列；
  RTWiden.lean 的 OddColumns.wider 证明三列扩张引理；
  RTMain.lean 的 OddColumns.prime_distance 是原坐标定理。
  RTAudit.lean 另核原步长、无向边两种方向、独立 n/k 参数及扩张公式。

  实测 Lean 4.36.0、Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
  及锁文件指定的上游缓存。四个原证明模块和一个题面核对模块从空目录
  编译，全部经官方 leanchecker 重放，12 项报告所用公理不超出 propext、
  Classical.choice、Quot.sound，见 proof/verification.txt。未逐模块重编
  或重放上游 Mathlib。包内不含工具链、上游缓存及编译件。

  已备同版本 Lean 和带 Git 记录的已编译依赖时，确保 lean 在 PATH 中：
  python3 -B proof/replay.py --packages /absolute/path/to/.lake/packages

  也可在装有 elan、Git、Python 的联网环境中按所附版本锁取得依赖：
  cd proof
  lake exe cache get Mathlib.Data.Nat.Prime.Basic Mathlib.Tactic.SplitIfs Mathlib.Data.ZMod.Basic Mathlib.Data.Nat.Prime.Infinite
  python3 -B replay.py

  第一种方式已实测。第二种需要从上游下载缺少的工具和缓存。
