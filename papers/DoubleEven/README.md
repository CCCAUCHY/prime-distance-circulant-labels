# 奇阶、偶步长与偶归一逆元：读者入口

**直接阅读**：[英文论文（PDF，15 页）](manuscript/double-even-inverse.pdf) · [中文完整证明](chinese/Proof.md) · [可编辑 TeX](manuscript/double-even-inverse.tex) · [英文核验说明](VERIFICATION.md)

## 证明了什么

设 n 为奇数，a、b 为偶数，8 ≤ a ≤ b、2b + 5 ≤ n、ab ≡ ±1 (mod n)。在原来的 n 个循环顶点上存在**同一个**整数单射 f。每个 r 沿 ±1、±a 的四个方向，|f(r+s)−f(r)| 都是素数。非边不限；b 是 a 的归一逆元，不是第三种步长。未断言统一的最大素数差、最小跨度或整条猜想。

- 纸面证明使用 Green–Tao 的已发表无条件推论 1.7。英文第 12–13 节说明本系统复杂度至多 1，如何验证局部与实数条件及取正的大盒。无需指定间距的素数对或 DHL。
- **一般 Lean 定理有一个明确的外部数学输入** `OddHeight.WideForms`。它定义在 `lean/OHInput.lean`，没有作为公理加入，也没有在本工程中证明 Green–Tao。图论步骤、四类整值高度、全部平移尾部、角块、重复块对、模素数局部条件、分离和原坐标的回绕均在 Lean 内处理。
- **两组纯内核实例**：`DoubleEven.Examples.pd21` 与 `pd27` 分别证明 PD(21,8)、PD(27,8)，向量对应三元组 (21,8,8) 和 (27,8,10)，不要求 WideForms。
- `lean/DEResult.lean` 的 `DoubleEven.double_even` 用自然数余数写前提，给出正步长定义；`DoubleEven.double_even_signed` 在 ZMod n 直接写乘积等于 ±1，结论展开为有向四步长。请看 [独立类型检查](checks/RawTypes.lean)，两者和两个实例均直接按目标类型验收，未新增证明假设。

## 先看哪些文件

| 文件 | 内容 |
|---|---|
| [中文证明](chinese/Proof.md) | 原始全文。第 5 节涵盖无界平移格；第 6、7 节说明外部输入及 Lean 坐标与书面坐标的对应。 |
| [本次重放](records/clean.log) | 新空目录的 23 次独立编译和 23 次官方检查器、原审计与独立类型审计、216 个不同公开定理的公理输出。 |
| [原始记录](history/rebuild.log) | 较早的 Lake 构建日志，独立保存，不代替当前复验。 |
| [五组向量](records/verify.log) · [结构压力检验](records/stress.log) | n ≤ 401 有 1,854 组；n ≤ 1001 有 12,216 组，四型各 11,418、272、263、263 组。这些是结构诊断数，不是全量整数标号数。 |
| [生成器](verify.py) | 枚举足够大的平移量，逐边试除。保证存在不代表给出统一的小运行时间界。 |
| [独立检查脚本](checks/check.py) | 不调用 Lean、不导入生成器：核验清单、回放记录、五组完整标号的四方向素数差和两组 Lean/论文向量，并直接枚举参数计数。 |

## 怎样使用

仅阅读不需要 Lean、Python 或 Git。只装了 Git 也可以解压查看 PDF、源码和日志；以下复算需另装相应工具。先在未改动的解压根目录检查，勿用 Python 的 `-O` 模式。

```sh
python3 -B checks/check.py
python3 -B verify.py --construct 27 8 10
python3 -B verify.py 401 --vectors
python3 -B verify.py 1001
```

Python 3.10+ 标准库即可。可另用 `sha256sum -c SHA256SUMS`；历史目录中的 original.sha256 指向原始输入布局，不能替代顶层清单。

**真正重放 Lean** 最方便的环境是 Linux，需 Git、Python、可用的 Lean 4.36.0（含 Lake、leanchecker）与锁定的依赖。工具链和第三方缓存不随包分发。若没有本地依赖，可先在配置好 elan 的环境中按锁取得（需联网）：

```sh
cd lean
lake exe cache get Mathlib.Data.ZMod.Basic Mathlib.Data.Nat.Prime.Basic Mathlib.Tactic.SplitIfs
cd ..
python3 -B -u replay.py
```

若已备好完全一致的依赖，可直接使用已实测的离线方式，PATH 要能找到固定版 Lean。把示例路径换成依赖仓库的共同上级路径；输出目录必须不存在。

```sh
python3 -B -u replay.py --packages /path/to/project/.lake/packages --work ../fresh-double-even
```

本次重放复用了九个锁定依赖的既有缓存，**没有复用本工程任何编译物**。脚本新建空目录并校验依赖提交、源文件散列和无旧工程对象，逐模块生成 .olean，每个模块单独运行同一工具链的官方 leanchecker。然后依次运行两份只读审计，核对实际公理逐项不超出 propext、Classical.choice、Quot.sound。这不是对整个 Mathlib 的全量重建。卷内保留原 `lean/replay.sh`，那是历史 Lake 路线，不能代替新增的原始类型审计。

## 编辑与归因

在 TeX 顶部的 `AuthorName`、`AuthorAffiliation` 两个空变量中填入实际署名及单位，用 pdfLaTeX 编译两次。文末列出 AI 参与、原文编号与页码。使用者应自行审阅、确认作者责任和发布权限。本件为私人研究资料，不主张首创或已发表；未随包附带第三方库、出版社 PDF、账户数据或访问凭据。
