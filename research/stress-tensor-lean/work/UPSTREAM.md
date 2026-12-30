# 上游复用

## 输入

题面以[私仓 v2 包](../input/README.md)为准。[只读核对脚本](check-input)按包的 SHA-256、包内清单及工作树逐一核对 24 个 Lean 源文件，另比对工具链和声明指纹。工作树含交接时尚未入提交的文件。只凭上游 HEAD 不能复原本次输入。

## 证明

* [UniqueCFT](../../unique-cft-lean/output/UniqueCFT) 提供方差归一化、耦合、条件预测、低能谱、球面 Markov 分隔及物理空间变换。[Probe](../output/StressTensor/Probe/Main.lean) 把给定磁场见证送入该模型，[Extraction](../output/StressTensor/Extraction/Main.lean) 在同一 Hilbert 空间上提取维数三的窗口分量。原题的磁见证已经给定，解答不调用唯一 CFT 挑战声明。
* [Ising I](../../ising-i-lean/output/IsingI) 提供磁矩和有序测试。[NonzeroQFT](../../nonzero-qft/output/NonzeroQFT) 的磁化、Wick 界、反射分解和格点 Riemann 和以及 [NonGaussianQFT](../../nonzero-qft/output/NonGaussianQFT) 的磁幂比较、配对和 Fourier 估计直接用于实际无限体积格点律。参见[磁单位](../output/StressTensor/Magnetic.lean)、[磁点外预测](../output/StressTensor/Joint/Spin.lean)和[联合反射正](../output/StressTensor/Reflection/Main.lean)。
* [Schwartz 完备性](https://github.com/TheorySwampland/osterwalder-schrader-reconstruction--lean/blob/main/OSReconstruction/SCV/SchwartzComplete.lean)直接用于[有限阶分布](../output/StressTensor/Bump/Uniform/Space.lean)的 Baire 论证。该本机源码发行版基于 [OSreconstruction 的 cf0904e3](https://github.com/xiyin137/OSreconstruction/tree/cf0904e34a7c146a9f312f601e3707dca4a87697)。依赖通过既有本地对象复用，保持原源码许可说明。
* Mathlib 复用实内积空间、滤子极限、球面投影、张量矩阵、测度论与有限维高斯分析。工具链固定为 `leanprover/lean4:v4.37.0-rc1`。

## 公开仓筛查

优先核对了[构造场论表](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/REPOSITORY.yaml)及[图谱表](https://github.com/ACACIA0047/research-atlas-comparator/blob/main/REPOSITORY.yaml)。本次读取的文件哈希如下。

| 文件 | SHA-256 |
| --- | --- |
| 构造场论表 | `793112b74cd2171c923c7694d09fce3a3d74197e3f487493211c6061f6f84336` |
| 图谱表 | `b2be3dad37fe381607ed329145269e10afbc4b31475b58761e7264f0e842e3d0` |

核查范围包括 [ising-model 的反射 Schwarz 界](https://github.com/phasetr/ising-model/blob/bb1a2dd19c8b70f33201daf130729ddb4790b66f/IsingModel/Conditioning/Reflection/RPSchwarz.lean)、[reflection-positivity 的物理 Hilbert 空间](https://github.com/mrdouglasny/reflection-positivity/blob/1cf718319c8f3b6ff3724a1a5781110aa9fc0630/ReflectionPositivity/PhysicalHilbertSpace.lean)、[QFTFramework](https://github.com/mrdouglasny/QFTFramework)、[PhysicsLogic](https://github.com/xiyin137/PhysicsLogic)和 [formal-conformal](https://github.com/Deicyde/formal-conformal)。此次查阅中未找到能直接给出 v2 指定两种一圈模板、全实格距及重叠 Ward 的声明。相应推导在本单元内完成，优先沿用与冻结模型同型的本地引理。这些查阅记录不表示把其他工程作为证明前提。

## 纸面路线

[主稿](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261215-stress-under-e/ATTEMPT.md)、[接合稿](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261215-stress-under-e/argument.md)与 [v5](https://github.com/ACACIA0047/research-release/blob/main/manuscript/three-dimensional-ising/stress-tensor/v5/en/paper.tex)用于定位和核对归一化。一般位移先在固定物理宽度下取格距极限，再令宽度趋零。这个顺序保留旋转和带增益伸缩在第一步的定性消去，避免额外索取一般速度下的收敛速率。
