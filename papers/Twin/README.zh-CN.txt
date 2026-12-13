素数距离循环图：h = 3t−1 与 h = 3t+1
=====================================

只看证明：打开 manuscript/prime-distance-three-slopes.pdf（3 页英文）或
proof/Proof.md（中文全文）。查看具体标号：examples/labels.txt 提供六组实例。
阅读这些内容不需要安装 Lean。

一、结果
--------
任取整数 t,r≥2 和 ε∈{−1,1}，令 h=3t+ε、n=hr、k=tr。
存在单射 a: ℤ/nℤ → ℤ，使所有 x 和 s=1,k 的 |a(x+s)−a(x)| 均为素数。
非边不加条件，负标签允许。没有断言所有参数共用一个边差上界或某个上界最优。
这是 Laison、Starr、Walker 的 Conjecture 18 所涉及的两个族，不是整个猜想。
文献编号按 https://arxiv.org/pdf/2106.02177#page=14 的第 5.2 节。

两列时乘 3 重排下标，原步长变成 3 和 ±2；三列时用模 h、模 3 的两个余数
记录位置。两个辅助图的边不同，却能用同一个扩张：在旧词整体加 29 之后，
把旧词的首三项和末三项分别接回左右。四个种子及全部差表在英文第 2 页和
中文第 2 节。辅助三元组环本身允许 3 整除组数；只有拉回原坐标才需要 3∤h。
最后把原顶点按连续的两项或三项分行，增加任意偶数列。这一步不改变行数。

二、核验摘要
------------
• 八个原始 Lean 模块、中文证明、verify.py、crosscheck.py、replay.sh、
  replay.log、lean-toolchain 和 lake-manifest.json 与输入包逐字节一致。
  lakefile.toml 只增加 SLAudit 根模块。proof/replay.log 是原八模块运行记录。
• 本次在空项目目录从头编译八个原模块和新增的 SLAudit；官方 leanchecker
  逐个重放 9/9 通过，23 份公理报告只出现 propext、Classical.choice、Quot.sound。
  记录见 proof/independent-replay.log，含九个锁定依赖提交和九份源码哈希。
  使用现有的第三方编译缓存，不是把整个 Mathlib 从头编译和重放。
• SLIndex 处理两种坐标及回绕；SLGrow 证明共同扩张；SLSeeds 以 decide +kernel
  核查四个种子；SLPull 取回原坐标。CTGrid、CTNormalize、CTTransfer 证明
  同奇偶列数的传递；SLMain 的 ThreeSlopes.both 与 integer_parameters 给出
  结论。新增 SLAudit.two、three 检查两入口；signed 展开整数参数、正负号和
  步长；undirected 直接检查无向边两种朝向。结论不依赖自定义图谓词的解读。
• Python 独立重算了 400 个辅助词、1,820 个原图实例及 4,216,680 项有向差。
  本次还将英文 PDF 的 20 组词、边差与接缝数据和示例与取值结果逐项比对。
  有限检查验证的是数据与实现；全称结论来自归纳证明。

三、复现
--------
解压后进入 PrimeDistanceThreeSlopes。先在 Git Bash 或 Linux 终端检查文件：
    sha256sum -c SHA256SUMS

生成原坐标标号需要 Python 3.8+，只用标准库；不要使用 -O。
    python3 -B proof/generate.py 2 2 -1
    python3 -B proof/generate.py 2 4 -1 2
前 3 项参数依次是 t、r、ε。省略最后一个参数时，按顶点 0,…,n−1 输出所有
标号；提供最后一个参数时只输出该顶点的标号。第二例 x=2，答案 48。
若系统命令是 python 而非 python3，可直接替换。复跑有限检查：
    (cd proof && python3 -B verify.py && python3 -B crosscheck.py)
预期输出见 examples/checks.txt 和 examples/crosscheck.txt。后者核对种子、
差表和原日志的一致性，不代替实际 Lean 重放。

重放需要 Lean 4.36.0、Git、Python 和下列版本的依赖，不包含工具链或二进制缓存。
    Lean     611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
    Mathlib  fc4f59e577feb1a4956671bc04ac18aaaf8cd842
其余八项依赖见 proof/lake-manifest.json。已有九个锁定的 Git 检出和相应的
.olean 时，把下列路径改成真实的 Lake packages 目录：
    python3 -B proof/replay.py --packages /absolute/path/to/.lake/packages

需要网络恢复依赖时，先安装 elan、Git 和 Python，再从解压根目录执行：
    cd proof
    lake exe cache get Mathlib.Data.Nat.Prime.Basic Mathlib.Data.ZMod.Basic Mathlib.Tactic.SplitIfs Mathlib.Data.Finset.Max Mathlib.Data.Nat.Prime.Infinite
    python3 -B replay.py
不要执行 lake update 改动依赖提交。replay.py 在临时空目录编译，遇到版本
不匹配、编译警告、公理名单异常或核重放失败即停止。若只需原版八模块检查，
在 proof/ 中运行 bash replay.sh；它保留新建的 .replay.* 目录。

四、文稿与来源
--------------
英文源稿可在 manuscript/ 目录用 pdfLaTeX 连续编译两遍。AuthorName 和
AuthorAffiliation 保持空白，请仅按真实贡献和责任填写。构造和原始 Lean
实现由 OpenAI Codex 完成，独立量词检查、英文文稿及打包由 OpenAI Dot
完成。文稿已披露 AI 参与。此为私下复核材料，不声称首创、同行评审或发表。
改稿前请校验压缩包；编辑后原 SHA256SUMS 将不再适用。

输入包 SHA-256：
PrimeDistance-ThreeT-PM1-Lean-20261212.zip
cf7da438ee650db9fa7d79eb5fb0566bc8d88dc0f002117e2b03d9a8b23a16f7
PrimeDistance-ThreeT-PM1-Certificate-20261212.zip
5785e4da18638db11f70cd523a9f8da897795fd6b59b98d83f9cd8ec57d1522f
