循环图 Circ(n,4) 的素数距离标号 ｜ 私人论文与形式证明
===================================================

直接打开 manuscript/prime-distance-four.pdf（英文，3 页）。
中文构造说明在 lean/Proof-zh.pdf。阅读两份 PDF 都不需要安装 Lean 或 LaTeX。

结论与范围
----------
在 4 ≤ n/2 的约定下，Circ(n,4) 有素数距离标号，当且仅当 n ≠ 9。
要求不同顶点的整数标号互异，且相邻顶点的标号差的绝对值是素数；
非边不受限制。论文的统一构造覆盖每个 n ≥ 10，Lean 已核验这一范围。

n = 8 的肯定结论和 n = 9 的否定结论分别来自 Laison、Starr、Walker
原文定理 28、17。原文还报告已检验到 n = 14。论文推论 3 的 n = 4k ± 1
（k ≥ 3）只需将顶点乘以 k 重新编号。两项文献结论、该推论及 Python
示例程序不在 Lean 主定理的核验范围内。本结果不覆盖一般 k。
原文编号见 https://arxiv.org/pdf/2106.02177 第 5.2 节。

署名与编译
----------
英文稿未署名，未投稿或公开。论文末尾已说明 AI 参与的工作。
用文本编辑器打开 manuscript/prime-distance-four.tex，在开头两行命令的
最后一对花括号内分别填入英文姓名（或拼音）和英文单位：
    \newcommand{\AuthorName}{}
    \newcommand{\AuthorAffiliation}{}
空项不会显示。若单位中含 &，请写成 \&。请在署名前核对全文和作者资格。
单个 .tex 文件包含参考文献与所有表格，不需要 BibTeX 或外部图片。
若需更新 PDF，可在装有常规 TeX Live 的电脑上进入 manuscript/，连续编译两次：
    pdflatex -halt-on-error prime-distance-four.tex
    pdflatex -halt-on-error prime-distance-four.tex

核验与重放（可选）
------------------
lean/ 是原证明包的完整内容，未改动。原始 PrimeDistanceFour-Lean.zip 的
SHA-256 为 dc82d62ee18e151855c2cd105d72954f7a106ebe8b91feb4124f818ab0bf108e。
lean/verification.txt 是保留的原始日志：从空目录编译 5/5，核验 8/8 个
公理清单，官方 leanchecker 对本项目 5/5 个模块逐一重放。并未重放整个
Mathlib。可先看 lean/Proof/Audit.lean 中直接写出的两个命题。

仅阅读或核对日志，无需配置环境。若另行重放，请先安装 Git、Python 3.9+、
Elan 及 Lean 4.36.0，进入 lean/ 后运行（首次取缓存需要联网）：
    lake exe cache get
    python3 replay.py
请勿运行 lake update。已有同版依赖时的离线命令、示例生成方式和源码索引
见 lean/README.zh-CN.txt。安装包和 Mathlib 等第三方依赖未附在 ZIP 内。
只生成并检查 18 个顶点的例子，进入 lean/ 后运行 python3 construct.py 18。

解压后、修改前，可在本文件所在目录用 sha256sum -c SHA256SUMS 校验
整包内容。修改署名或重新生成 PDF 后，相关文件的校验和会相应改变。

