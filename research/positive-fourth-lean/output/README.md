# Strict negativity of the fourth cumulant for a three-dimensional Ising tangent

[主定理](PositiveFourth.lean) · [任意归一化探针](PositiveFourth/Common.lean) · [原稿对照](PROOF.md) · [构建与核验](SETUP.md)

## 结论

对三维立方格上单位耦合、零外场、最近邻铁磁 Ising 模型的每个临界自由态 $ν$，存在严格递增的正整数列 $N_j$ 和同一个非零、中心化的标量 Osterwalder–Schrader 场律 $μ$。令 $a_j=1/N_j$，以固定的非负紧支撑探针 $ψ$ 处的标准差为单位。归一化磁化场的律在 Schwartz 强对偶上弱收敛到 $μ$，全部混合 Schwartz 矩也沿此列收敛。极限满足 OS II 增长条件，且有严格正的反射配对。

对每个非负非零实 Schwartz 测试 $f$，有

$$
\kappa_{4,μ}(f)
=\int \omega(f)^4\,dμ(\omega)
-3\left(\int \omega(f)^2\,dμ(\omega)\right)^2 <0 .
$$

因此每个这样的测试自身都给出非高斯边缘，包括归一化探针。另有四个非负光滑紧支撑测试，闭支撑两两不交，其在 $μ$ 下的联合四阶累积量严格为负。

任意非负非零实 Schwartz 探针 $p$ 都可用同一半径列。换探针时将 $μ$ 沿 $\omega\mapsto c_p\,\omega$ 推前，其中 $c_p=(\int\omega(p)^2\,dμ)^{-1/2}>0$。给定 $p$ 后，场律对所有测试保持固定。每个测试在原格点列的尾部也有正亏损下界，常数和尾部起点均可依赖测试。没有取不可数个测试的共同概率一事件。

## Statement

For every critical free state of the zero-field, unit-coupling nearest-neighbor Ising ferromagnet on $\mathbb Z^3$, there are strictly increasing positive integer radii $N_j$ and one centered, nonzero scalar OS law $μ$. At mesh $1/N_j$, the magnetization field normalized by its standard deviation at a fixed probe converges weakly on the strong Schwartz dual and in all mixed Schwartz moments to $μ$. For this single law, the fourth cumulant displayed above is strictly negative for **every** nonnegative, nonzero real Schwartz function. Four nonnegative smooth compactly supported tests with pairwise disjoint closed supports also have a strictly negative joint fourth cumulant in the same law.

The radii can be chosen before the normalization probe. Changing that probe to $p$ multiplies the field by the single positive constant $c_p$ above. The limiting law in those units is fixed before any test is chosen. For each specified test the lattice deficit stays bounded away from zero eventually, with a test-dependent bound and starting index.

## Lean interface

命名空间为 `ConstructiveQFT.Model.Ising3D.ScalingLimit`。主入口为 `import PositiveFourth`。完整类型在 [PositiveFourth.lean](PositiveFourth.lean)，可在 [Verify.lean](Verify.lean) 查看无新增谓词的独立类型检查。

| 声明 | 实际内容 |
| --- | --- |
| `CriticalState.exists_strict_fourth_qft_limit` | 给定 $ν$ 先取 $N,μ$，明写正整数半径、递减网格、弱收敛、混合矩、方差单位、同网格正场单位、非零律、OS、全测试积分不等式与分离四点严格不等式 |
| `CriticalState.exists_positiveFourth_all_probes` | $\forall ν\,\exists N,μ$，基础律满足全套结论，且 $\forall p\,\exists c>0$，同一 $N$ 及 $c$ 倍推前律对探针 $p$ 满足全套结论 |
| `exists_positive_fourth_qft_limit` | 无参数存在性，构造所需临界自由态 |
| `PositiveFourthLimit.fieldLimit` | 为给定 $N$ 给出原定义的 `IsFieldLimit`，避免只保留某个网格的存在性 |
| `PositiveFourthLimit.connected_neg` | 按题面集合分拆定义，同一测试重复四次的连通矩严格为负 |
| `PositiveFourthLimit.not_gaussian` | 对指定 $f$ 排除任意均值和任意非负方差的高斯律 |
| `PositiveFourthLimit.eventually_deficit` | 对给定 $f$，存在 $d_f>0$，使原列最终有 $-\kappa_{4,j}(f)>d_f$ |
| `ProbeMomentsConverge.abs_fourthDeficit_le` | 逐点 $|g_i|\le f_i$ 时成立的混合四点绝对值比较 |

`CriticalState` 是固定题面在加边界自发磁化阈值处的自由盒柱集极限。实测试为 `SchwartzMap (Point 2) ℝ`，其中 `Point 2` 的三个坐标含一个时间坐标。`FourthTangent` 来自已核验的 B。`PositiveFourthLimit`、`StrictFourth` 和 `NegativeSeparatedFourth` 分别汇总同列结论、全称积分不等式和存在性的非负分离见证。解答无额外数学假设。

## Scope

本项证明严格递增整数半径的子列命题。原稿另述的二幂半径、二幂指标正下密度与全距离两点函数严格幂改进均未作为已证结论。没有声称带符号测试普遍严格、所有测试共用一个数值缺口或所有格距的全极限。

The result is subsequential with actual standard-deviation normalization. It gives neither a dyadic restriction nor a density statement. It does not assert a common numerical gap or strict negativity for all sign-changing tests.
