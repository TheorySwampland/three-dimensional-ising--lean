# Atlas 方差子列的证明对应

两个原题使用同一个确定的严格递减格距列 $a_j=1/N_j$ 和同一场律。符号与同仓 `doc/non-gaussian-limit/{zh,en}/` 双语稿对应。[#89](../input/atlas/problem/0089-ising-subsequential-qft-existence/statement.md) 是允许高斯极限的 Q-V。[#13 的 VarianceNonGaussian](../input/atlas/problem/0013-three-dimensional-ising-limit/statement.md#variancenongaussian) 是 Q-V-NG，要求该律有一个非高斯实 Schwartz 边缘。本证明取边缘测试为 $f_\star$ 本身。`Gaussian` 在 `gaussianProbe` 中描述测试函数的形状。

## 共同见证

[Common](AtlasTangent/Common.lean) 的 `AtlasTangent.exists_common` 接受任何临界自由态 $\nu$。它返回同一 $N,\mu_\star$ 的 `PositiveFourthLimit`、`IsVanishingMesh` 和 `IsVarianceNormalizedLimit`。正测试的严格第四累积量与分离四窗见证均保留在第一项。`atlasLimit` 用的自由态就是 $\nu$，用的嵌入就是 `normalizedMagnetization ν.val gaussianProbe`。

[VarianceNonGaussian](AtlasTangent/VarianceNonGaussian.lean) 由 `criticalState_nonempty` 取得一个临界自由态，并在共同见证上以 `PositiveFourthLimit.not_gaussian` 排除所有均值和所有非负方差的高斯分布。[Main](AtlasTangent/Main.lean) 展开前一结论中的网格、极限和重建条件，保留原顺序所需的见证，去掉非高斯条件。两条定理均无参数、无附加假设。

## 与双语稿的对应

两版的 `model.tex` 以 `eq:gaussian` 固定测试和场单位，方差定标定理的标签为 `main:gaussian`。其证明见 `gaussian.tex` 的 `sec:gaussian`。`gaussian:lower` 对应 `gaussian_secondMoment_lower`，`gaussian:multiple` 对应 `FourthTangent.changeUnit` 及 `changeProbe`。`eq:star-pair` 对应 `positiveReflectedPairing`。`field:polynomial` 对应 `polynomialCluster`，经 `polynomialCluster_smul` 得到 `eq:star-cluster`。反射正性在 Lean 中直接由换单位后的格点矩收敛与时间镜面传给极限律，稿内也可把各次系数按次数缩放后应用原场的反射正性。

| 稿内文件与标签 | Lean 入口 | 对应内容 |
| --- | --- | --- |
| `model.tex`，`sec:model` 与 `main:field` | [Convergence](AtlasTangent/Convergence.lean) 的 `criticalBeta_eq`、`cylinder_eq`、`freeBoundary_iff`、`fieldMeasurableSpace_eq` | 旧题的布尔边界与新题的归纳类型。加边界定义的临界点是定义相等，有限自由盒中的事件指示乘权重与按事件求和一致。两边都用 Schwartz 强对偶的 Borel 结构。 |
| `eq:normalization` | [Gaussian](AtlasTangent/Gaussian.lean) 的 `gaussianProbe_apply` 和 [Normalization](AtlasTangent/Normalization.lean) 的 `varianceNormalized` | $f_\star(x)=\exp(-\sum_i x_i^2)$。三维零阶 Hermite 张量按 $\sqrt 2$ 伸缩并校正常数。每个正实格距都有无序绝对可和性、有限二阶矩、严格正的标准差和可测嵌入。 |
| `record.tex`，`record:select`、`eq:balance`、`record:budget`、`record:deficit` | [Selection](AtlasTangent/Selection.lean) 的 `exists_tangent_with_decay` | 同一抽取映射同时保留泡和界和向后续半径的易感率比。前者供严格第四累积量使用，后者给 `SelectedPointwiseDecay`。 |
| `field.tex`，`field:limit`、`field:moments` | [Convergence](AtlasTangent/Convergence.lean) 的 `inLaw`、`inMixedMoments` | 在 `Filter.map mesh atTop` 下将推前律的积分写回自旋积分。每个正格距的连续性和自旋空间紧性给可积性。极限只沿同一列取。 |
| `field:mirror`、`field:pairing`、`record:pair`、`eq:pair` | [Reflection](AtlasTangent/Reflection.lean) 的 `polynomialReflectionPositive`、`vanishesOnDiagonal_of_disjoint`、`positiveReflectedPairing` | A 的时间镜面给正性，拼接任意两项的因子给可积性。另取正时间紧支撑测试 $h$，反射后闭支撑分离。两因子张量在相碰对角线的邻域为零，全部阶导数消失。所得 `ZeroTest 2 2` 属于同一 Schwinger 族，配对严格为正。 |
| `field:decay`、`field:cluster` | [CompactCluster](AtlasTangent/CompactCluster.lean)、[ClipBound](AtlasTangent/ClipBound.lean)、[ClipDensity](AtlasTangent/ClipDensity.lean)、[Clustering](AtlasTangent/Clustering.lean) | 任意方向、任意有限个实 Schwartz 因子，允许重叠和空乘积。紧支撑联合测试的空间平移 OS 公理由 A、B 和换单位定理给出。Atlas 另要求下面的多项式极限。 |
| `detection.tex`，`detection:units`、`detection:ratio`，`model.tex` 的 `eq:unit` 与 `eq:osgrowth` | `FourthTangent.changeUnit`、`HasOSMoments.smul`、`mixedMoment_fieldLaw_smul` 和本单元 `changeProbe`、`polynomialCluster_smul` | 在固定列上按 $c_\star=(\mathbb E_\mu\Phi(f_\star)^2)^{-1/2}>0$ 改变单位。第 $n$ 阶矩乘 $c_\star^n$，弱收敛、混合矩收敛、中心性、单位方差、OS II 增长和正配对属于同一推前律。 |
| `strict.tex`，`strict:window`、`strict:comparison`，`model.tex` 的 `main:strict` | `BubbleScales.strictFourth`、`FourthTangent.negativeSeparatedFourth`、`PositiveFourthLimit.not_gaussian` | 在同一场律下，每个非零非负测试重复四次给出严格负值。对四个支撑分离的非负紧支撑测试只主张存在性。对角非高斯见证可以取归一化测试。 |
| `verification.tex`，`sec:verification` | [Verify.lean](Verify.lean)、[两份验收记录和完整类型](../work/verification/) | 这里的两个 Atlas 题名均由 `72201c4` 指定。A、B 及原边缘题的 Comparator 是 `3cb1ac6`。正窗加强定理有自己的类型检查。 |

## 两个量词的细节

**每个正格距。** `singleSite_le_secondMoment` 先在 $x,y\in\mathbb Z^3$ 的积指标上展开二阶矩，以绝对可和的 Schwartz 权交换积分与求和。令 $w_x=a^3f(ax)$。对非负 $f$，每项 $w_xw_yG(y-x)$ 非负。因 $G(0)=1$ 且 $f_\star(0)=1$，原点自项即给 $Z_a^2\ge a^6$。粗网格也满足，可直接消去标准差与倒数。通用探针的尾部正性本身不足以完成这一步。

**所有远移与所有 Schwartz 因子。** 记 $T_vg(x)=g(x-v)$，$U_B(f)=\prod_i \operatorname{clip}_{[-B,B]}(\Phi(f_i))$。对紧支撑因子，A 中有限格点的 `abs_clippedMomentCovariance_cutoff_le_cross` 与 `absoluteCrossCovariance_le_of_pointwiseDecay` 给出固定 $B$ 下的 $O(1/\|v\|_\infty)$ 上界。先固定 $v$ 传至弱极限。这个估计没有使用 $v_0=0$。三维上确界范数趋于无穷对应题面的 `cocompact (Point 2)`。

A 的 `exists_probeFieldLaw_secondMoment_seminorm` 给出一个连续半范数 $q$。取二阶矩极限，利用平移不变和方差非负，得到 $\mathbb E|\Phi(T_v u)|\le q(u)$。原律下对任意平移向量组 $v_i$ 有

$$
\left|\mathbb E U_B((T_{v_i} f_i)_i)-\mathbb E U_B((T_{v_i} f'_i)_i)\right|
\le B^{n-1}\sum_i q(f_i-f'_i) \qquad (n\ge1).
$$

空乘积的差为零。同样控制拼接后的乘积和两组各自的期望，截断协方差族便对测试等度连续。紧支撑实 Schwartz 测试稠密，趋零性质延拓到任意两组测试。A 的 `exists_uniform_clippedMomentCovariance_error` 提供一致 $C(f,g)/B$ 误差，故原多项式协方差也趋零。最后以矩平移不变性还原未平移的第二个边缘期望。换单位时两项都乘 $c_\star^{n+m}$。

`import all` 只用于取回 A 里已证明的内部估计，包括截断积差、有限交叉协方差和截断可积性。Lean 的最终传递公理检查覆盖这些依赖。

## Scope for the English manuscript

The two Atlas checks use the same reciprocal meshes and the law in the units of $f_\star(x)=e^{-\sum_i x_i^2}$. The normalization is well-defined at every positive real mesh. The convergence is subsequential. The compact positive-time test witnessing the strictly positive reflected norm plays a different role from $f_\star$. Polynomial clustering holds for arbitrary real Schwartz factors under translations escaping every compact subset of three-dimensional spacetime. The marginal at $f_\star$ itself is non-Gaussian.

The formal statements supply the Euclidean hypotheses for scalar OS reconstruction and a nonzero one-field norm. Neither formal statement constructs Wightman operators. Neither requires dyadic radii, positive density of selected scales, a pure power, uniqueness of the limit law or conformal covariance. The two checks settle precisely Q-V and Q-V-NG as stated in the locked Lean project. They do not settle the main problem of Atlas #13.

## 旧稿索引

[#89 的原始来源表](../input/atlas/problem/0089-ising-subsequential-qft-existence/source/entry.md#proof-claim-and-verification-status)列出欧氏切线、正则性和换探针论证。[非高斯原稿](https://github.com/TheorySwampland/research-atlas-cache/tree/b70dac2fe7f9283ad3f8e57bc2a0a178a962e002/problem/0013-three-dimensional-ising-limit/attempt/20261211-critical-magnetic-path/paper)的 `statement.tex` 中 `thm:field` 以及 `field.tex` 中 `eq:variance`、`eq:seminorm`、`eq:detect`、`eq:witness` 对应定标、矩界和同列严格性。这里取严格递增正整数半径，未形式化原稿中更强的二幂与下密度主张。上表用双语稿标签定位，排版编号可随稿件变化。
