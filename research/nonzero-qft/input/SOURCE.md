# 命题 A 的来源

摘录固定到题面仓库提交 `3cb1ac6f220125060ea5463d13f57245c1469758`。数学摘录中的仓库内链接已转为固定链接。

## Lean 原文

以下保留上游导入、命名空间和命题 A 的声明及占位符。 [Challenge.lean](https://github.com/ACACIA0047/constructive-qft--comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Challenge.lean#L1-L15)

```lean
module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.ContinuumField

/-! Scaling limits of the critical three-dimensional lattice Ising magnetization. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped Topology

/-- A. Some critical magnetization subsequence reconstructs a nonzero scalar QFT. -/
theorem exists_nonzero_qft_limit :
    ∃ (ν : CriticalState) (μ : FieldLaw), IsQFTTangent ν μ := by
  sorry
end ConstructiveQFT.Model.Ising3D.ScalingLimit
```

## 数学题面

以下保留共享的场与收敛定义，以及 A 的题面条目。 [statement.md](https://github.com/ACACIA0047/constructive-qft--comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/problem/ising-3d/scaling-limit/statement.md#a-nonzero-qft)

Let $\nu$ denote an infinite-volume free-box Gibbs state at $\beta_c$. For a real Schwartz test $f$ write $M_a(f)=a^3\sum_{x\in\mathbb Z^3}\sigma_x f(ax)$ and $X_a=z(a)M_a$, where $z(a)>0$ depends only on the mesh. A subsequential limit is a weak limit of the probability laws of $X_{a_j}$ under $\nu$ on the strong Schwartz dual $\mathcal S^\prime(\mathbb R^3)$ along positive meshes $a_j\to0$. Write $\Phi$ for a continuum magnetization field with that law. [Evidence](https://github.com/ACACIA0047/constructive-qft--comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/problem/ising-3d/evidence.md)

### A. Nonzero QFT

* Claim: There exist a critical state $\nu$, a normalization $z(a)$ and a sequence $a_j\to0$ such that $X_{a_j}$ converges in law to a centered field $\Phi$. For every finite family of real Schwartz tests $f_1,\ldots,f_n$, $\mathbb E_\nu\prod_i X_{a_j}(f_i)\to\mathbb E\prod_i\Phi(f_i)$. The moment distributions of $\Phi$ are Euclidean invariant. Restricted to tests flat on the coincidence diagonals, they form a scalar Osterwalder–Schrader (OS) family satisfying the OS II growth bound across orders. For some real test $f$ compactly supported in $x_0>0$, the squared one-field OS norm is $\mathbb E[\Phi(\theta f)\Phi(f)]>0$, where $\theta$ denotes time reflection.
* Reading order: [Challenge.lean](https://github.com/ACACIA0047/constructive-qft--comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Challenge.lean) · [IsFieldLimit](https://github.com/ACACIA0047/constructive-qft--comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Foundation/Limit.lean) · [IsQFTTangent](https://github.com/ACACIA0047/constructive-qft--comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Foundation/ContinuumField.lean).
* Deviation: The subsequential construction uses the lattice susceptibility to fix the normalization. A quantifies over the normalization.

## 题面证据

以下摘录题面仓库对应的证据条目。 [evidence.md](https://github.com/ACACIA0047/constructive-qft--comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/problem/ising-3d/evidence.md#main-target)

| Target | Manuscript evidence | Remaining proof obligation |
|---|---|---|
| [A. Nonzero QFT](https://github.com/ACACIA0047/constructive-qft--comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/problem/ising-3d/scaling-limit/statement.md#a-nonzero-qft) | Using the lattice susceptibility to set the normalization, the manuscripts construct one subsequence along which the field law and all mixed moments converge to those of $\Phi$. Its moments satisfy the OS reconstruction conditions, and some positive-time smearing creates a one-field vector of positive norm. [Selected field][selected] · [Growth bound][growth] · [Reflected norm][witness] | Formalize this subsequence construction and its OS properties. |

[selected]: https://github.com/TheorySwampland/ising-model/blob/36e3c9e22d37d20ee714ba5ce6797b92056a3e5d/research/critical-3d-ising-conformal-limit/work/euclidean-tangent-field.md#L19-L37
[growth]: https://github.com/TheorySwampland/ising-model/blob/36e3c9e22d37d20ee714ba5ce6797b92056a3e5d/research/critical-3d-ising-conformal-limit-gpt-6-astra-pro-3.3.4/work/regularity-transfer.md#L9-L27
[witness]: https://github.com/TheorySwampland/research-atlas-cache/blob/bf8c05f80cfb6ef18dab8468a131e19e17d329eb/problem/0089-ising-subsequential-qft-existence/problem.md#L65-L73

## 手稿版本

* 题面采用 `TheorySwampland/ising-model@36e3c9e22d37d20ee714ba5ce6797b92056a3e5d`。该版本的选择子列手稿使用格点磁化率 `χ_N` 归一化，并把场律收敛、全部混合矩收敛及去除接触项的协方差放在同一子列上。方差归一化手稿给出紧性与矩转移的分解，正则性手稿给出跨阶 Schwinger 分布估计。 [所选子列](https://github.com/TheorySwampland/ising-model/blob/36e3c9e22d37d20ee714ba5ce6797b92056a3e5d/research/critical-3d-ising-conformal-limit/work/euclidean-tangent-field.md) · [方差场](https://github.com/TheorySwampland/ising-model/blob/36e3c9e22d37d20ee714ba5ce6797b92056a3e5d/research/critical-3d-ising-conformal-limit-gpt-6-astra-pro-3.3.4/work/variance-field.md) · [正则性转移](https://github.com/TheorySwampland/ising-model/blob/36e3c9e22d37d20ee714ba5ce6797b92056a3e5d/research/critical-3d-ising-conformal-limit-gpt-6-astra-pro-3.3.4/work/regularity-transfer.md)
* Atlas #89 的 `24f1092a125a9e933aeaad91a675bada59158d70` 版本保留固定高斯探针的原始命题。题面证据中的正反射配对引用使用 `bf8c05f80cfb6ef18dab8468a131e19e17d329eb` 版本的同一条目。书面复核对应手稿提交 `bf9aed1c8cc355f13b384adebdf6e61f00820961`，查阅了固定探针归一化和严格正反射范数的推导。以 `git diff` 比对，该提交至 `36e3c9e` 的上述三篇手稿内容相同。 [Atlas #89](https://github.com/TheorySwampland/research-atlas-cache/blob/24f1092a125a9e933aeaad91a675bada59158d70/problem/0089-ising-subsequential-qft-existence/problem.md) · [书面复核](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/a722fedb9ed234a86b93970e30ffcc32a6a0c9f5/research/records/89-ising-qft-proof-review-2026-10-18.md#4-exact-normalization-and-an-explicit-nonzero-os-vector)
* Aizenman、Duminil-Copin 与 Sidoravicius 的 arXiv 第 3 版给出自由边界热力学极限的背景，以及临界 Gibbs 态唯一性所需的定理 1.2 和推论 1.4、1.5。最近邻三维模型满足反射正性和瞬态性。Sokal 的引理 2.2 给一般的场极限紧性路线。 [临界 Gibbs 态](https://arxiv.org/pdf/1311.1937v3) · [Sokal](https://www.numdam.org/item/AIHPA_1982__37_4_317_0/)

## Lean 上游

题面状态表指向 `phasetr/ising-model@bb1a2dd19c8b70f33201daf130729ddb4790b66f`。该提交固定 Lean 和 mathlib `v4.29.0`，本工程固定 `v4.37.0-rc1`。下列核对基于该提交的源码。 [题面状态表](https://github.com/ACACIA0047/constructive-qft--comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/problem/ising-3d/scaling-limit/status.toml) · [工具链](https://github.com/phasetr/ising-model/blob/bb1a2dd19c8b70f33201daf130729ddb4790b66f/lean-toolchain) · [mathlib 版本](https://github.com/phasetr/ising-model/blob/bb1a2dd19c8b70f33201daf130729ddb4790b66f/lakefile.toml)

| 声明 | 假设与结论 |
|---|---|
| [`IsingModel.gks_first`](https://github.com/phasetr/ising-model/blob/bb1a2dd19c8b70f33201daf130729ddb4790b66f/IsingModel/Inequalities/GKS.lean#L84) 和 [`IsingModel.gks_second`](https://github.com/phasetr/ising-model/blob/bb1a2dd19c8b70f33201daf130729ddb4790b66f/IsingModel/Inequalities/GKS.lean#L316) | 有限简单图，`J ≥ 0`、`h ≥ 0`、`β > 0`。分别给出有限自旋集关联非负，以及两个关联的乘积由指标集对称差的关联上界。 |
| [`IsingModel.Ambient.tendsto_correlationAlongExhaustion_correlationInfinite`](https://github.com/phasetr/ising-model/blob/bb1a2dd19c8b70f33201daf130729ddb4790b66f/IsingModel/AmbientLattice/CorrelationInfinite/Basic.lean#L199) | 在相同铁磁假设下，沿有限图穷尽收敛到每个自旋集的实值极限关联。穷尽中的有限图为环境图的诱导子图。 |
| [`IsingModel.Lebowitz.lebowitz_four_zero_field`](https://github.com/phasetr/ising-model/blob/bb1a2dd19c8b70f33201daf130729ddb4790b66f/IsingModel/Inequalities/Lebowitz/LebowitzFour.lean#L215) | 零场铁磁有限图上，四个两两不同的格点的四点关联，以三个配对的二点关联乘积之和为上界。 |
| [`IsingModel.Ambient.correlationInfinite_latticeGraph_cubicExhaustion_cor_4_3_5_h0`](https://github.com/phasetr/ising-model/blob/bb1a2dd19c8b70f33201daf130729ddb4790b66f/IsingModel/Concrete/LatticeGraphCorrelation/UniformMagCorrelationTrivialCor4_3_5.lean#L38) | 方盒穷尽的零场极限关联满足 Glimm–Jaffe Cor. 4.3.5 的归纳步。两额外格点彼此不同且都在已有有限集外。推进至测试函数的统一矩估计需要处理重复指标、求和及归一化。 |

题面的 `IsFreeBoundaryState` 需要用一个概率测度实现全部有限柱集的极限。从上游关联极限出发的适配包括同一盒 Gibbs 权重、柱集指示函数的自旋多项式展开，以及把实值极限实现为概率测度。`Deicyde/atlas-lean@035e1808ca0c8983682b74153a02628d616d77ce` 给出 `StatMech.Ising.exists_infiniteVolumeState` 与 `StatMech.Ising.freeState_isInfiniteVolumeState`，使用 Prokhorov 紧性为自由边界盒选取弱收敛子列；题面还需要全序列的柱集极限。 [自由盒概率测度与弱子列](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/PhyslibExt/CondensedMatter/IsingModel/InfiniteVolume.lean#L242-L298)

本工程以完整有限自旋求和证明 Griffiths–Kelly–Sherman 不等式，采用 `exp(k σ) = cosh(k) + σ sinh(k)` 展开及双份自旋变量替换。对嵌套盒，先把小盒配置解释为大盒配置的限制，约去无耦合外部自旋的分配数，再按第二不等式逐条加入铁磁键。有限柱集的一致极限给出 `criticalState_nonempty`。Lean 实现使用本工程的单项式、盒权重和配置限制证明。 [Friedli–Velenik，定理 3.49](https://unige.ch/math/folks/velenik/smbook/Ising_Model.pdf) · [有限不等式](../output/NonzeroQFT/Griffiths.lean) · [盒比较](../output/NonzeroQFT/GriffithsBox.lean) · [概率测度](../output/NonzeroQFT/FreeState.lean)

有限盒的 Wick 上界使用 Aizenman 的源切换思路。对两份自旋的同一条边，`exp(k (u + v))` 在 `u,v ∈ {−1,1}` 上是 `u + v` 的二次多项式，其非负系数依次为 `1`、`cosh(k) sinh(k)`、`sinh(k)^2 / 2`。因此双份配分函数可以对有限的带标号边副本及其两种颜色求和。源的模二计数给主标号选择同分量搭档，交换颜色给出单步配对上界。对插入标号归纳得到允许重复格点的 `hasFreeBoxWickBound`。 [Aizenman 1982，定理 12.1](https://doi.org/10.1007/BF01205659) · [有限展开](../output/NonzeroQFT/CurrentExpansion.lean) · [源切换](../output/NonzeroQFT/CurrentSwitching.lean) · [盒上界](../output/NonzeroQFT/CurrentStep.lean)

## 旋转与分析

* Qiu 的 `IsingScaling.IsTwoPointTangent.rotation_invariant` 对易感率归一化的二点差分测度证明 O(3) 不变性，允许原点的原子。核对版本为 `d356bb2f5c5a5966d608cc900ccd372c81373389`，工具链为 Lean 4.34.0-rc2。该定理的插入阶数为二；本题的 OS 家族覆盖全部阶数。[Lean 声明](https://github.com/whyihaveyou/rp-rotation-lean/blob/d356bb2f5c5a5966d608cc900ccd372c81373389/MathlibProbe/IsingTwoPointRotation.lean#L16-L35) · [论文第 7 节](https://arxiv.org/html/2611.35889v1#S7)
* 本工程移植的 Hermite 展开来自 `gaussian-field@1283a2721377a36e80672799fcc1f69a494c8ea0`，用以在三维 Schwartz 空间构造紧的坐标实现。[上游 Hermite 展开](https://github.com/mrdouglasny/gaussian-field/blob/1283a2721377a36e80672799fcc1f69a494c8ea0/SchwartzNuclear/HermiteTensorProduct.lean) · [移植说明](../output/vendor/gaussian-field/ORIGIN)

* 在证明手稿 (A5) 时使用了 Bochner 定理的有限维版本；输入为连续正定函数，输出为其正 Fourier 测度。已将上游声明的三个依赖模块移植到固定工具链。[Bochner 源码](https://github.com/mrdouglasny/bochner/blob/58405ecd328cf8383a1c0b53d37605fe61a0b3f6/Bochner/Main.lean) · [移植记录](../output/vendor/bochner/ORIGIN)
* Yukawa 壳的 Fourier–Laplace 归一化用到 OSforGFF 的标量 Laplace 积分。实际高阶点插入的谱截止使用了 Hilbert6 的无界自伴谱定理、定义域刻画及 Borel 函数演算。[标量积分](https://github.com/mrdouglasny/OSforGFF/blob/fef84a82937dfd2bb7f672108a72da329d3ef0fd/OSforGFF/General/LaplaceIntegral.lean) · [无界谱演算](https://github.com/hilbert6/hilbert6/blob/833d80ea0ab6792a5b1ee1b013310f45c1c27d1e/Hilbert6/Spectral/Unbounded/FunctionalCalculus.lean) · [移植记录](../output/vendor/hilbert6/ORIGIN.md)

## 周期格红外估计与有限盒比较

采用 Atlas 提交 `035e1808ca0c8983682b74153a02628d616d77ce` 中的定量块红外估计。第一个结论把周期格块平均二点函数控制为归一化零 Fourier 模加上零模已除去的格林函数块平均乘以逆温度的倒数。第二个结论用维数、块基数、周期及动量截断半径控制格林函数的块平均。两个有限体积结果允许工程直接对题面的正边界磁化和自由边界二点函数取极限。[Atlas 定量估计](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/Atlas/StatisticalMechanics/Code/FrontierA/IsingTorusBlockQuantitative.lean) · [所取源码和移植记录](../output/vendor/atlas/ORIGIN)

有限模型比较逐一识别自旋符号、立方盒、内部最近邻键和所有跨边界键。归一化后，两边的自由 Gibbs 概率测度相等，正边界原点自旋的期望也相等。自由盒概率测度全列弱收敛，因而 Atlas 所选子列定义的自由态就是题面的自由态。[自由模型](../output/NonzeroQFT/AtlasBoxFree.lean) · [正边界磁化](../output/NonzeroQFT/AtlasBoxPlus.lean) · [自由态](../output/NonzeroQFT/AtlasFreeState.lean)
