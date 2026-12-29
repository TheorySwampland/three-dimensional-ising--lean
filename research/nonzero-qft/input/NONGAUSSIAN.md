# 三维 Ising 非高斯性的题面与来源

## 题面

使用 [constructive-qft--comparator 提交 `3cb1ac6f220125060ea5463d13f57245c1469758`](https://github.com/ACACIA0047/constructive-qft--comparator/tree/3cb1ac6f220125060ea5463d13f57245c1469758)。以下摘录保留类型和量词，省去题面中的证明占位符。命名空间为 `ConstructiveQFT.Model.Ising3D.ScalingLimit`。

```lean
theorem exists_non_gaussian_qft_limit :
    ∃ (ν : CriticalState) (μ : FieldLaw), IsQFTTangent ν μ ∧ HasSeparatedConnectedMoment μ

theorem Auxiliary.NonGaussianity.exists_nonGaussian_tangent (ν : CriticalState)
    (p : NormalizationProbe) :
    ∃ (a : ℕ → ℝ) (μ : FieldLaw), IsProbeTangent ν p a μ ∧ HasNonGaussianMarginal μ
```

* [命题 B](https://github.com/ACACIA0047/constructive-qft--comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Challenge.lean#L16-L19)要求场律 $μ$ 同时满足 OS 切向场条件和分离支撑的非零高阶累积量条件。
* [辅助命题](https://github.com/ACACIA0047/constructive-qft--comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Auxiliary/NonGaussianity.lean)固定 $ν$ 和一个非负非零探针 $p$，要求在按 $p$ 定标的某条极限子列上存在非高斯的一维边缘分布。见[定义](https://github.com/ACACIA0047/constructive-qft--comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Foundation/ContinuumField.lean#L86-L137)和[数学表述](https://github.com/ACACIA0047/constructive-qft--comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/problem/ising-3d/scaling-limit/statement.md#b-non-gaussian-qft)。

从该提交的根目录生成两个配置，解答工程中分别保存为 [comparator-b.json](../output/comparator-b.json) 和 [comparator-marginal.json](../output/comparator-marginal.json)。

```sh
uv run script/problem/problem.py comparator-config ising-3d/scaling-limit NonGaussianQFT --solution NonGaussianQFT.Challenge
uv run script/problem/problem.py comparator-config ising-3d/scaling-limit NonGaussianLimit --solution NonGaussianQFT.Challenge
```

## 证明来源

先前数学手稿属于本机 `research-atlas-cache`，提交 `b70dac2fe7f9283ad3f8e57bc2a0a178a962e002`，目录为 `problem/0013-three-dimensional-ising-limit/attempt/20261211-critical-magnetic-path/paper/`。用该提交可复原采用的手稿。形式化沿用了折叠电流、避标、环层访问和四阶矩亏损的思路。

* `fourth.tex` 中的一般加权不等式在这里仅取有限支撑所需的形式。Lean 采用三类边占据数，并用逐层探查替代逐边行走。
* `scale.tex` 的删点论证改为逐边恢复。滑动红外界在临界自由态通过实空间差分直接证明，逆能量估计使用指数衰减核和 Fourier 变换。
* `reflection.tex`、`annulus.tex` 中的普通双电流存活概率只需要在易感率增长结论的反设下取极限。折叠电流上的估计保留有限盒，用对充分大盒半径成立的形式传递。
* `capacity.tex` 和 `energy.tex` 中的平衡电荷与连续逆谱论证由格点上的截断覆盖、跨尺度能量估计和帐篷函数细分取代。
* `field.tex` 中比题面更强的量词并未全部移入。这里用严格递增整数半径列，同时保留 A 所需的尺度控制。增长定理是平方易感率比值无界，分离测试的结论是四阶累积量非零。

## 上游 Lean 证明

[命题 A 的依赖记录](SOURCE.md)适用于本工程。另从 [openai/math 的 Ising 目录](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Probability/Ising)适配有限铁磁图的外场协方差比较，提交为 `231fff3d84657fd4e36282e32c099d048bbe6b68`。四个文件的对应关系和修改记录保存在 [ORIGIN](../output/vendor/openai-math/ORIGIN)，版权许可见 [LICENSE](../output/vendor/openai-math/LICENSE)。[DSSInfluence](../output/NonGaussianQFT/Deletion/DSSInfluence.lean)包含 [Ding–Song–Sun 推论 1.3](https://arxiv.org/abs/2107.09243) 的证明。[外场二阶变分](../output/NonGaussianQFT/Deletion/DSSVariation.lean)、[图模型转换](../output/NonGaussianQFT/Deletion/DSS.lean)和[有限删点比较](../output/NonGaussianQFT/Deletion/Finite.lean)在本工程中接续完成。
