# 三维临界 Ising 场的方差归一化子列

在 [research-atlas-comparator@72201c4](https://github.com/ACACIA0047/research-atlas-comparator/tree/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b) 中，**#89 Main** 要求一条确定的严格递减格距列，方差归一化的临界 Ising 场沿此列收敛到非零标量 OS 场。**#13 VarianceNonGaussian** 还要求同一场律有非高斯实 Schwartz 边缘。解答先得到后一项，再保留前一项所需的见证。

| Atlas 题名 | 参考声明 | 同名证明 | 配置 | Comparator |
| --- | --- | --- | --- | --- |
| #89 Main，Q-V | [Challenge](../input/atlas/lean/ResearchAtlas/Atlas0089IsingSubsequentialQftExistence/Challenge.lean) | [Main](AtlasTangent/Main.lean) | [89](comparator-89.json) | [accepted](../work/verification/comparator-89.json) |
| #13 VarianceNonGaussian，Q-V-NG | [Challenge](../input/atlas/lean/ResearchAtlas/Atlas0013ThreeDimensionalIsingLimit/VarianceNonGaussian/Challenge.lean) | [VarianceNonGaussian](AtlasTangent/VarianceNonGaussian.lean) | [13](comparator-13.json) | [accepted](../work/verification/comparator-13.json) |

2026-12-12 UTC，两份报告的题面比对、公理检查和 Lean 默认内核均通过。运行环境为 macOS，使用共享缓存和题面指引中的无 Linux 沙箱参数。两项均为无附加假设的存在定理。

```lean
#check ResearchAtlas.Atlas0089IsingSubsequentialQftExistence.exists_variance_normalized_subsequential_limit
#check ResearchAtlas.Atlas0013ThreeDimensionalIsingLimit.VarianceNonGaussian.exists_variance_normalized_non_gaussian_subsequential_limit
```

## 结论范围

固定三维立方格、最近邻铁磁、单位耦合、零外场、由加边界自发磁化定义的临界逆温度和自由盒极限态。令

$$
f_\star(x)=e^{-\sum_{i=0}^2x_i^2},\quad
M_a(f)=a^3\sum_{z\in\mathbb Z^3}\sigma_z f(az),\quad
Z_a=\sqrt{\mathbb E M_a(f_\star)^2}.
$$

* 每个 $a>0$ 均有 $Z_a^2\ge a^6$，格点和绝对收敛。嵌入 $M_a/Z_a$ 可测，各固定阶的测试乘积可积。
* 在同一个 $a_j=1/N_j\downarrow0$ 上，强 Schwartz 对偶的 Borel 概率律弱收敛，所有实 Schwartz 混合矩收敛。极限中心化，$f_\star$ 的二阶矩为一。
* 同一场律的矩分布具有全欧氏不变性，限制到相碰对角线平坦的测试得到同一标量 OS 家族和 OS II 跨阶增长。正时间多项式反射形式可积且非负，任意两组实 Schwartz 因子的混合矩在任意方向远移下聚类。
* 存在另一个正时间紧支撑测试 $h$，其反射配对 $S_2(\theta h,h)>0$。#89 允许高斯律。本证明给出的 $f_\star$ 边缘与任意均值、任意非负方差的实高斯律都不同。

[共同见证](AtlasTangent/Common.lean)还保留非零非负测试上的逐测试严格负第四累积量和一组非负分离四窗的严格负见证。Lean 题面止于欧氏重建假设和严格正的反射范数。没有另外形式化由此构造 Wightman 理论的重建定理。

收敛只沿一条子列。没有给出全格距收敛、唯一性、纯幂振幅或指数、共形协变及核定标。#13 的 Main、VarianceFull、SubsequentialQFT、SubsequentialCFT 和 ClassicalVanishing 均在本单元范围之外。

## 证明与复现

* [证明对应](PROOF.md)按同仓双语稿的标签定位格点估计、换单位、反射和聚类。[输入](../input/README.md)保存题面及出处，[上游记录](../input/UPSTREAM.md)说明实际复用与未采用的候选。
* [构建与核验](SETUP.md)给出从 Git 或私有源码导出恢复的命令。工具链为 Lean 4.37.0-rc1，mathlib 为 `31ce06ea`。[兼容包](vendor/cqc/ORIGIN.md)保留 Atlas 要求的 `e5a34e2` 定义，并补入 A、B 要求的 `3cb1ac6` 下路径不重叠的四个 Foundation 模块。
* [Verify.lean](Verify.lean) 核对完整类型、传递公理与实际导入。[Lean 日志](../work/verification/lean.txt)记录两个最终定理的传递公理均为 `propext`、`Classical.choice` 和 `Quot.sound`，无 Challenge 导入。分题核验见[状态](../work/STATE.md)。
* A、B 和原非高斯边缘命题属于 [constructive-qft--comparator@3cb1ac6](https://github.com/ACACIA0047/constructive-qft--comparator/tree/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit)。本项目使用它们的底层证明和 [PositiveFourth@90bf29f](https://github.com/TheorySwampland/three-dimensional-ising--lean/tree/90bf29fe63ea8bdc8c07896cf9082d7ee2d4be45/research/positive-fourth-lean/output)，仅以本页列出的两个 Atlas 名称验收。
