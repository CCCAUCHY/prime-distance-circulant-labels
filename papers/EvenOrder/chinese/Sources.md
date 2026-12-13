# 连接所用原包

原包共同使用 leanprover/lean4:v4.36.0，Mathlib 提交 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。SOURCES.json 列出九个依赖提交、原包 SHA-256、每个复用模块的原路径和 SHA-256。相同文件只取一次，没有更改模块内的定义或证明。旧包辅助审计模块 CTAudit 与 DVAudit 不作为依赖。

## [1] PrimeDistance-Divisibility-Paper-and-Lean.zip

- 259962 字节
- SHA-256 `28186956c37fc0eddcc42a4080adb3bf61814a3c302bf6f67aa6e820fc32dc66`
- DVMain 的 DivisiblePD.by_divisibility 处理 k∣n，DVNoSix 的 DivisiblePD.NoSix.no_six 处理反例。

## [2] PrimeDistance-ColumnTransfer-Paper-and-Lean.zip

- 251074 字节
- SHA-256 `a169d1db367db695d23c4fb39583e4e6f6721b39b723ba63f602b7bb3f02ca14`
- CTMain 的 ColumnTransfer.family r t 给出 PD((2t+1)r,tr)，要求 r,t≥2。

## [3] PrimeDistance-ThreeT-PM1-Lean-20261212.zip

- 23166 字节
- SHA-256 `cf7da438ee650db9fa7d79eb5fb0566bc8d88dc0f002117e2b03d9a8b23a16f7`
- SLMain 的 ThreeSlopes.family t r h 给出 h=3t±1 的无筛法结果。

## [4] PrimeDistance-OddSlope-Lean-20261212.zip

- 81878 字节
- SHA-256 `70fcece7cd8bcd727dbd8a5193d079ccfed1e8b099483a20d99d41823d090368`
- OSMain 的 OddSlope.family、OSBounded 的 OddSlope.million 和 OSPublished 的 OddSlope.specialize_DHL 处理奇系数。

## [5] PrimeDistance-EvenSlope-Lean-20261212.zip

- 89874 字节
- SHA-256 `46ac4d7b65446c86fa96c124f48cb04057d39d66471240374b690677536243a3`
- ESMain 的 EvenSlope.family、ESBounded 的 EvenSlope.million 和 ESPublished 的 EvenSlope.specialize_DHL 处理偶系数。ESInitial 的 EvenSlope.initial 另给 h=4t±1 的无筛法结果。
