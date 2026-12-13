# 偶数约化高度与四余数判定

> 此页保留的是上一阶段的范围和当时的验收数字。全偶阶主结果、唯一外部输入及当前联编请看[新版完整证明](even-order.md)和[总说明](../README.md)。

[英文论文](../supplements/earlier-paper/prime-distance-height.pdf)　·　[偶高度构造的完整证明](even-height.md)　·　[四余数完整证明](classification.md)　·　[递归素数证书](pairs.md)

## 原坐标与适用范围

取自然数 n,k，满足 2≤k、2k≤n。设 g=gcd(n,k)，h=n/g，t=k/g。顶点是 ℤ/nℤ，目标是找到**同一个整数单射** A，使对任意 x、y，若 y−x 为 ±1 或 ±k，就有 |A(y)−A(x)| 为素数。顶点标签本身不必是素数，对非边无约束。记该性质为 PD(n,k)。

**定理。** 只要 h 是偶数，PD(n,k) 一定成立。这里没有 h 模 t 的限制，也不需要 g≥2。h 是长步 k 在 ℤ/nℤ 中的阶。“h 偶”与“n 偶”不同。例如 (6,2) 的 h=3，它不是本定理的例外，而是根本不在本定理内。

为对照以前的结果，定义：

- C：g≥2，且 t 整除 h−1、h+1、h−2、h+2 中的至少一个。
- C₂：g≥2，且 t 整除 h−2 或 h+2 中的至少一个。
- E：g≥2，t≥5 为奇数，h=2qt+2（q≥1）或 h=2qt−2（q≥2）。
- P=11·10^53+4553。令 T₁=⌊(P−1)/2000⌋−1=55·10^49+1，T₂=⌊(P−1)/666⌋，Tₑ=⌊(P−1)/581⌋。

| 情形 | 原坐标结论 | Lean 入口 | 须显式传入的外部数学结论 |
|:---|:---|:---|:---|
| h 偶，g≥2 | 成立 | `EvenHeight.signed`、`HeightUnion.original` | SimpleForms |
| h 偶，g 不限 | 成立 | `HeightUnion.even_height` | SimpleForms |
| h 偶，g=1 | 成立 | `HeightUnion.coprime` | 无 |
| h 偶，g≥2，且 t=1 或 g 奇 | 成立 | `HeightUnion.cases_free` | 无 |
| C | 恰排除 (6,2) | `ElementaryUnion.classification` | DHL[50,2] |
| h 偶或 C | 恰排除 (6,2) | `HeightUnion.classification` | 两者 |
| E | 成立 | `PairUnion.original` | SimpleForms |
| E 且 t≤Tₑ | 成立 | `PairUnion.original_finite` | 无 |
| C₂ 且 t≤T₂ | 恰排除 (6,2) | `PairUnion.two` | 无 |
| C 且 t≤T₁ | 恰排除 (6,2) | `PairUnion.four` | 无 |

“无”指除卷内已证明的内容外，不再需要外部数学结果作为参数。无界定理使用的两项输入均有已发表的无条件证明，不是猜想；它们的解析数论证明没有在此工程形式化。SimpleForms 的证明使用 Green–Tao 的[推论 1.7，第 1763 页](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n3-p08-p.pdf#page=13)。DHL[50,2] 见 Polymath 的[预印本第 8 页，定理 3.2(i)](https://arxiv.org/pdf/1407.4897#page=8)。

**不要混用各行。** 截止值仅限制约化步长 t，不能代替 C、C₂ 或 E 的条件。没有由这组截止值推出“只要 h 偶且 t 很小，所有例子都已有无外部输入的 Lean 证明”。相反，若额外落在第 3、4 行的初等范围内，就连 t 上限也不必设。历史特例亦按各自完整条件保留。

## 证明路线

1. 因为 n=hg、k=tg，所以 gcd(h,t)=1。若 h 为偶数，则 t 为奇数。若 g 为奇数，n 偶而 k 奇，[有限阶梯构造](stair.md)直接适用。特别地，g=1 时 h=n，k 与偶数 n 互素，于是 k 为奇数。这就是从原来的 g≥2 版本得到任意 g 版本所缺的那一步，Lean 中以 `HeightUnion.coprime` 单独证明。若 t=1，则 k=g≥2，由[整除族](base.md)直接完成，因为 h 不等于 3。
2. 只剩 g 偶、t≥3、2t<h。等号 h=2t 与互素性矛盾。取高度恰为 h 的两列，按原坐标 2i,2i+1 放 Xᵢ, Xᵢ+2。只需控制两种普通边差，不做加高，故不需要以前的接缝条件。所有无序支撑互异。对模 3 取 j=⌊h/(3t)⌋+1、a=3j、Xᵢ=⌊ai/h⌋。由 h<at<2h 和 0<a<h，往前 1 步的取整差是 0 或 1，往前 t 步是 1 或 2。回绕时另减 a，不影响模 3。其余素数模数均可取 Xᵢ=i mod 2。每个模数下取 p=1 即可满足独立 p 这个局部条件。
3. [偶高度证明](even-height.md)给出全部不等式、复杂度与增长盒、奇异级数和原坐标回绕的细节。完整的 `EvenPair.SimpleForms` 数学证明也见[一般仿射型引理](green-tao.md)。此处每个图边型的 z 都为 0，独立的素数 p 并不参与标号。应用[扩列规则](base.md)，把 2 列变成 2+2u=g 列，u=(g−2)/2。取 u=0 即覆盖初始宽度。由此得到 PD(hg,tg)=PD(n,k)。
4. 对任一正向步长 s，将正向结论应用于 x−s，再交换端点，即得反向边。此操作并不另选标号。`EvenHeight.signed` 使用带符号整数步长；`HeightUnion.original` 和 `even_height` 使用任意两顶点 x,y，二者都回到原图。
5. 若 h 偶或 C，则 PD(n,k) 当且仅当 (n,k)≠(6,2)。h 偶时上文已经给出正例且 h≠3；C 时直接用[四余数分类](classification.md)。合并定理的签名同时列两项输入，只分别调用相应分支。并不能由此声称已解决所有偶 n 或原猜想的所有情形。

## 两个不在四余数族中的例子

取 (n,k)=(36,14) 或 (48,14)。这两例的 g=2，t=7，约化高度分别为 18、24，模 7 分别为 4、3，都不在 ±1、±2 中。由于 3t=21，取整参数 j 分别为 1、2。下面每个 Xᵢ 代表相邻的两个标签 Xᵢ 和 Xᵢ+2。

    h=18:
    0  9  18  27  36  45  52  61  70
    79  88  97  116  125  134  143  152  161

    h=24:
    0  9  18  27  34  43  52  61
    68  77  86  95  102  111  120  129
    136  157  166  175  194  227  236  275

例如第一例从下标 33 长跳到 11，差为 154−47=107；下标 35 与 0 的闭环边差为 163。[第一个例子](../examples/36-14.json)和[第二个例子](../examples/48-14.json)列出全部标签和正向差值计数。可用 `python3 -B checks/height.py` 独立验两种方向。生成器只做有界尝试，找不到时不作否定判断。例子依靠整数试除即可检验，不用解析定理，也不拿样例代替全称证明。

## 形式化范围

原始偶高度证明 17 个模块，与上一版 152 个模块有 12 个完全相同；其余 5 个是 EHFloor、EHForms、EHPairs、EHCore、EHResult。新版另加 HeightElementary、HeightRaw、HeightAudit 三个文件。只核对初等路线的导入闭包为 13 个文件，不含 EPSystem；只核对偶高度无界原坐标路线的闭包为 19 个文件，不依赖 DHL 和大素数证书。160 个模块的完整联编和公理记录见[联合重放](../records/clean.log)。
