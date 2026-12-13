循环图 Circ(n, 5) 的素数距离标号
================================
私人研究稿 · 2026-12-12

直接阅读：manuscript/prime-distance-five.pdf（3 页，含全部数值证书）。
无需安装 Lean 或 Python。第 1 页给结论，第 2 页证明任意规模的扩张，
第 3 页列出 21 个起点。可编辑原稿为同目录的 .tex。作者、单位默认空白；
若以后确定署名，在文件开头改 \AuthorName、\AuthorAffiliation 两个变量即可。
本文没有投稿或公开。构造、形式化和写作均使用了 AI 辅助。

一、结论与边界
---------------

对每个奇数 n ≥ 13，把整数标号依次写在顶点 0, 1, …, n−1 上。
所有标号互异。每个顶点 i 到 i+1、i+5（下标模 n）的标号绝对差，
都属于 {2, 3, 5, 7, 11, 13, 17}。反向边同理。非边没有任何要求。

  n = 13：标号在 0 到 17 之间。
  n = 15：标号在 0 到 18 之间。
  奇数 n ≥ 17：恰好使用 0, 1, …, n−1，不重不漏。

因此在最后一档，最大标号减最小标号为 n−1，已不能更小：
n 个互异整数至少占 n 个连续整数的位置。这一简单下界在文中说明；
Lean 已证明的是上述可实现的精确标号范围、满射及全部边差条件。
不声称 n = 13、15 的跨度，或统一上界 17 已经最优。

本结果对应 Laison、Starr、Walker 的猜想 18 中固定 k = 5 的剩余分支。
原文约定 k ≤ n/2。偶数 n ≥ 10 为肯定、n = 11 为否定，均见原文定理 17，
本包不重证。这里没有解决一般 k，也不主张文献优先权。
原文 §5.2：https://arxiv.org/pdf/2106.02177#page=14
期刊文献：https://doi.org/10.1016/j.disc.2013.06.005

二、如何构造和复核
------------------

长度 13 至 35 的奇数直接查第 3 页第一张表。对任意奇数 n ≥ 37，令
  t = ⌊(n−37)/18⌋， m = n−18t。
m 恰落在 37 至 53 的九个奇数之一。查第二张表时，该行只给出中间段；
前面加 P = (8,5,2,9,12)，后面加 Q = (3,0,7,4,1)，才是整行 W。
examples/seeds.json 和 Lean 源码直接列出整行，不需要另加 P、Q。

取 A = (8,5,2,9,12,15,10,13)，D = (16,11,14,17,6,3,0,7,4,1)。
每一步把 W 的每项加 18，再把 A 拼到前面、D 拼到后面，共做 t 步。
A 和 D 正好用尽 0 至 17，旧标签平移后从 18 起，故新旧标号不冲突。
两端始终保留 P、Q，旧内部差不变。两个内接缝上，一步差为 13、3，
五步差分别为 (17,11,5,17,17) 和 (5,7,11,5,13)；末端回到开头的
一步差为 7，五步差为 (5,5,5,5,11)。A、D 内部的差也见第 2 页表格。
每块都足够长，没有一步或五步边能跨越两个接缝。这就是全称归纳的关键。

可选示例：在解压后的 PrimeDistanceFive 目录中执行（仅需 Python 3.9+）：

    python3 examples/construct.py 55
    python3 examples/construct.py 55 --at 54
    python3 examples/construct.py --check

第一条输出全部 55 个标号，并检查互异性、范围和所有环边。
第二条直接查顶点 54 的标号，输出 1，不用先生成整个数组。
第三条独立检查 21 行、接缝和 Lean 中的数表，并核对从 13 至 1001 的
495 个奇数阶的递归构造和直接生成。输出见 examples/checks.txt。
这些测试不替代归纳证明。Python 代码本身没有形式化。

三、Lean 证明与审计
-------------------

可先读 lean/Proof/Audit.lean 中四个不借助自定义谓词的命题：
  indexed_contract      Fin n 编号，直接写出模 n 的一步、五步。
  undirected_contract   ZMod n 顶点，四个方向的边，只有单射与素数条件。
  bounded_contract      另给出小阶例外的标号范围和统一边差上界 17。
  consecutive_contract  奇数 n ≥ 17 时逐点证明每个 0 ≤ z < n 都取到。

其余四个模块依次为 Statement（词、差与取值条件），Extension（扩张、闭环、
任意次迭代），Seeds（21 个起点及长度分类），Circulant（转成无向循环图、
连续标号）。奇数的条件统一写作 n % 2 = 1。

Lean 4.36.0，Mathlib 固定提交 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。
lean/verification.txt 记录了本项目在空目录中从源码编译、5 个模块逐一通过
官方 leanchecker 重放和 14 项关键声明的公理审计。所用公理只在
propext、Classical.choice、Quot.sound 三者之内。编译和重放按固定的
第三方导入环境进行，不重放整个 Mathlib，也不把缓存当作本项目的证明。

如已有 Git、Python 3.9+ 和 Elan，且可下载指定 Lean 版本及依赖，
可选重放步骤如下。先在解压目录内进入 lean 子目录：

    cd lean
    lake exe cache get Mathlib.Data.Nat.Prime.Basic Mathlib.Data.Fin.Basic Mathlib.Data.Fintype.Card Mathlib.Data.ZMod.Basic
    python3 replay.py

首次运行须联网下载工具链和依赖，包内不含这些大型第三方文件。
请保留版本锁，不要运行 lake update。已有同版本预编译依赖时可离线运行：

    python3 replay.py --packages /path/to/.lake/packages

也可在 lean 目录里运行 lake build；该指令编译项目，不取代重放和公理审计。
若单独重编论文，在 manuscript 目录中运行两次 pdflatex prime-distance-five.tex。
在解压后的 PrimeDistanceFive 根目录可用 sha256sum -c SHA256SUMS 核对文件。
