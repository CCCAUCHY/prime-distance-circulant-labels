# 奇数阶非互素情形的宽 3 定理

本包处理以下全部参数。设 \(h\) 为奇数，\(t\) 为偶数，且
\(8\le t,\ 2t+5\le h,\ \gcd(h,t)=1,\ t\nmid(h-1),\ t\nmid(h+1)\)。
则有一个单射 \(F:\mathbb Z/(3h)\to\mathbb Z\)，同时对所有顶点和所有步长
\(\pm 1,\pm 3t\) 给出素数绝对差。非边无条件。

**证明范围。** 数学证明使用已发表的 Green–Tao 推论 1.7。Lean 核验了从显式参数 `OddHeight.WideForms` 到上述全称结论的完整推理。Green–Tao 的分析数论定理本身未在本包中形式化。四个样例各有完全独立于这一参数的 Lean 证明。没有使用 DHL、预指定间距的无穷素数对、额外公理或本地代码求值代替证明。

## 阅读与接线

- `Core.md` 给出新的算术化简。`Proof.md` 包含两个角块、重复边、周期格、两种高度、所有局部条件、Green–Tao 推论的适用性和原坐标回绕证明。可离线阅读。
- `lean/W3Arithmetic.lean` 证明 `DoubleEven.w3_data`、`W3Data.width`、`W3Data.no_rel`、`W3Data.full_height`、`Frame.w3_unequal_l` 及 `Frame.w3_sep`。关键是 \(\gcd(3h,3t)=3\)，短关系中横向系数为 3 的倍数。宽度 \(w\) 也是 3 的奇倍数且不等于 3。
- `lean/W3Lift.lean` 将原方格引理中依赖互逆条件的部分接到新算术上。`Frame.w3_link_unique` 检查同一无序块对的型唯一，`w3_local_all` 处理所有素数处的局部条件，`w3_solve` 只产生 `EvenPair.Form.z = 0` 的型。`w3_realize` 从原图顶点取同一个整数标号。没有列内取逆后更改单位接缝的步骤。
- `lean/W3Result.lean` 导出 `WidthThree.pd` 与 `WidthThree.signed`，参数顺序完全相同。`ColumnTransfer.PD` 位于 `CTGrid.lean`。`OddHeight.WideForms` 位于 `OHInput.lean`，使用 `EPSystem.lean` 的一般线性型定义。
- `lean/W3Examples.lean` 给出四组整数表和 `WidthThree.Examples.pd_63_24`、`pd_81_24`、`pd_81_30`、`pd_111_48`。采用 `decide +kernel`、无重复表及整数试除证书。

```lean
import W3Result

example (gt : OddHeight.WideForms) {h t : ℕ}
    (ho : h%2=1) (te : t%2=0) (lo : 8 ≤ t) (ha : 2*t+5 ≤ h)
    (cop : Nat.gcd h t=1) (hm : ¬t ∣ h-1) (hp : ¬t ∣ h+1) :
    ColumnTransfer.PD (3*h) (3*t) :=
  WidthThree.pd gt ho te lo ha cop hm hp
```

需要四个方向的显式结论时使用 `WidthThree.signed gt ho te lo ha cop hm hp`。精确类型见 `replay.log`。已经纳入同一基础模块的总工程只需添加四个 `W3*.lean` 文件，其中 `W3Examples` 仅供样例。引理沿用前卷命名空间以共享定义。

## 重放

在解压目录运行。Python 脚本只用标准库，请启用断言。

```sh
sha256sum -c SHA256SUMS
python3 check_vectors.py
python3 verify.py --construct 21 8
python3 verify.py --construct 27 8
python3 verify.py --construct 27 10
python3 verify.py --construct 37 16
python3 verify.py 151 --vectors
python3 verify.py 301
cd lean
bash replay.sh
lake env lean Reach.lean
```

Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Mathlib 精确提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。保留 `lean-toolchain`、`lakefile.toml` 和 `lake-manifest.json`。本包不含工具链、第三方源码或缓存。全新环境需要可取得这些锁定版本的 Lean、Git、Lake、Python 3 及缓存。若依赖和 Mathlib 缓存已预置，可用 `OFFLINE=1 bash replay.sh` 跳过获取。`check_lock.py` 逐一检查 9 个 Git 版本和 Lean 提交。`REPLAY_BASE=1` 可选重放旧模块的检查器。

本次采用独立工程目录，复用已锁定的第三方依赖缓存，未复制旧工程构建产物作为本卷证明。`stage.log` 记录从源码构建主定理及其工程内依赖。`replay.log` 记录 27 个工程模块的最终构建、官方 `leanchecker -v` 对 4 个新增模块逐个重放并返回 0，以及 `Audit.lean` 对 22 个声明的检查。旧 `CTGrid` 的模块系统提示不影响编译。主定理和四个样例的 `#print axioms` 仅列 `propext`、`Classical.choice`、`Quot.sound`。显式参数仍须检查定理类型。

`Reach.lean` 是独立于证明的依赖检查。它从最终声明递归扫描本工程内声明的类型和证明体，遇 Lean 或 Mathlib 等上游模块便停止。`reach.log` 中四方向主定理可达 1353 个工程声明，包含 `WideForms` 而没有 `DoubleEven.Hyp`、`of_hyp`、`double_even`、`double_even_signed`。四个具体样例也不依赖 `WideForms`。

## 独立计算记录

`check_vectors.py` 直接解析 Lean 表，核对 `verify.log`，用筛法检查单射、四方向共 1344 条有向边，以及三列坐标的扭转接缝。结果在 `sieve.log`。

| \((3h,3t)\) | 高度 | 有向边数 | 标号跨度 | 最大边差 |
|---|---|---:|---:|---:|
| (63,24) | I | 252 | 1123 | 1123 |
| (81,24) | I | 324 | 2050 | 2039 |
| (81,30) | I | 324 | 1549 | 1549 |
| (111,48) | II | 444 | 1571 | 1571 |

`verify.py --construct h t` 可按合法参数生成一组标号，使用有限商上的差分约束及逐渐扩大的搜索框，未提供统一的运行时界。`verify.log` 和 `extended.log` 分别覆盖 \(h\le151\) 的 731 组、\(h\le301\) 的 3534 组。后者含轮廓 I 的 2994 组和 II 的 540 组，共核对 4464096 条正步边。批量检查验证结构、偏移、边、模 2、3、5、7 赋值和邻块数。仅表中四组额外生成实际整数标号。全称证明依靠 `Proof.md` 与 Lean 的一般推理。

## 来源和复用

原问题见 [Laison–Starr–Walker，第 5 节猜想 18](https://arxiv.org/pdf/2106.02177#page=14)。解析输入见 [Green–Tao, Linear equations in primes, Annals of Mathematics 171 (2010), Corollary 1.7](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n3-p08-p.pdf#page=13)。本卷每个固定图的型系统复杂度至多 1，适用无条件部分。

23 个未修改的基础模块来自私有基线 `PrimeDistance-Double-Even-Inverse-Proof-Lean-20261213.zip`，SHA-256 为 `e8e1e224074b80727a6499004e814bbaf35b2d48904397dd22b1ff9c94da89c9`。`lean/baseline.sha256` 给出成员哈希。`lean/audit_reuse.py` 校验这些文件并在内存中按明确替换重建 20 段证明，与 `W3Lift.lean` 精确比较。复用限于图和方格的通用证明，前卷的互逆定理不适用于这里。无需取得旧压缩包即可复验。
