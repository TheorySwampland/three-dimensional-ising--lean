# From one probe to the positive cone

本单元对应 2026-12-11 的 [Theorem field](../input/paper/statement.tex#L16-L25) 及其[证明](../input/paper/field.tex)。表中行号指 [b70dac2 的原件](https://github.com/TheorySwampland/research-atlas-cache/tree/b70dac2fe7f9283ad3f8e57bc2a0a178a962e002/problem/0013-three-dimensional-ising-limit/attempt/20261211-critical-magnetic-path/paper)。A、B 的模块名相对于 [d683008 的输出目录](https://github.com/TheorySwampland/three-dimensional-ising--lean/tree/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output)。

## 证明

**一次选列。** 取临界自由态 $ν$。记 $G(x)=\mathbb E_ν[σ_0σ_x]$，$Q_N=[-N,N]^3\cap\mathbb Z^3$，$χ_N=\sum_{Q_N}G$，$B_N=\sum_{Q_N}G^2$。B 已证存在 $0<δ<1$ 使 $χ_N^2/N^{3+δ}$ 无界。按 B 的记录尺度选择与 A 的平衡条件，得到严格递增正整数半径列，并有 $B_N\le Cχ_N^2/N^3$。固定探针的严格亏损允许调用 B 的同列抽取定理。将刚才的泡界与抽取映射复合，保留同一 $C$。此时半径、归一化和 OS 场律 $μ$ 已全部确定。

**一个任意位置的窗口。** 取非负、非零、紧支撑的光滑实测试 $h\le1$，其非零区域在最大范数下直径至多一。令 $a=1/N$，$ψ$ 为固定探针，$Z_N$ 为含体积元 $a^3$ 的原始磁化在 $ψ$ 处的标准差。令 $S=\{x:h(ax)\ne0\}$，$w_x=Z_N^{-1}a^3 h(ax)$。对每个 $x\in S$，映射 $y\mapsto y-x$ 将 $S$ 单射到 $Q_N$。故 $|S|\le27N^3$，空集时也成立。由 A 的 $a^3χ_N\le KZ_N^2$ 及同列泡界，

$$
A=\sum_{x\in S}w_x^2,\qquad Aχ_N\le27K,\qquad
P=\sum_{x,y\in S}G(y-x)^2\le27 Cχ_N^2 .
$$

记 $Y=\sum_{x\in S}w_xσ_x$，$V_N=\mathbb E_ν Y^2$，$D_N=3V_N^2-\mathbb E_ν Y^4$。B 的加权估计给出 $V_N^4\le9A^2P D_N$。由 B 的探针方差正性和同列矩收敛，$V_N\to V_μ(h)>0$。在 $V_N>0$ 的尾部，上式先给 $D_N>0$，因此可以放大系数，得到

$$
V_N^4\le M D_N,\qquad M=9\cdot27 C(27K)^2.
$$

传入同一极限即得 $0<V_μ(h)^4\le M[-\kappa_{4,μ}(h)]$。窗口无需平移到原点，也无需其中心恰落在某张网格。常数 $M$ 不依赖窗口，左边的方差随窗口变化。

**从窗口到任意 Schwartz 测试。** 对四个实测试记 $D_μ(g)=-\kappa_{4,μ}(g_0,g_1,g_2,g_3)$。中心化后它等于三个二点乘积之和减去四点矩。A 的单步 Wick 界在四个插入标号上给出格点系数非负，标号可以落在同一格点。经自由盒柱集收敛传入热力学极限。固定网格上，A 的张量展开与绝对可和性将三个配对项和联合矩写成同一组有序四元组的和。每项的系数均为非负的格点亏损，四个测试只通过其乘积出现。因此

$$
\forall i,x,\quad |g_i(x)|\le f_i(x)
\quad\Longrightarrow\quad |D_μ(g)|\le D_μ(f).
$$

这里先在网格上证明，再由已选列的二阶、四阶混合矩收敛传入极限。任给非零 $f\ge0$，在 $f$ 的一个正值点附近取上述 $0\le h\le f$，便得 $-\kappa_{4,μ}(f)\ge-\kappa_{4,μ}(h)>0$。对 B 的分离见证，先在互不相交的开邻域中构造四个非负光滑紧支撑包络，再用同一比较。原见证非零，故包络的联合累积量严格为负。

**更换探针。** 给定 $p$，$V_μ(p)>0$。由二阶矩收敛，新旧标准差之比趋于 $\sqrt{V_μ(p)}$，因而在尾部为正。取 $c=V_μ(p)^{-1/2}$。弱极限为 $c$ 倍场的分布，各阶混合矩和连通矩均乘以 $c^n$。OS 反射正性通过将 Borchers 测试的第 $n$ 项乘以 $c^n$ 保留，跨阶增长使用 $c^n\le e^c n!$。归一化的 $a^3$ 在分子与标准差中相消，故与原稿的磁化比值一致。

## Lemma map

| Manuscript location | Lean entry | What is used or changed |
| --- | --- | --- |
| [statement.tex 3–9](../input/paper/statement.tex#L3-L9), [field.tex 14–24](../input/paper/field.tex#L14-L24) | [`CriticalState.exists_fourthTangent_with_bubble`](PositiveFourth/Selection.lean) | B's `Growth`, `RecordScale`, `Bubble`, `Binder` and `Detection` supply one OS tangent with a retained bubble bound. This uses unboundedness on some scales, without the manuscript's all-distance power theorem or dyadic density argument. |
| [field.tex 4–12](../input/paper/field.tex#L4-L12) | [`SmallWindow.lattice_support`](PositiveFourth/Window.lean), [`SmallWindow.variance_pow_four_le`](PositiveFourth/Bound.lean) | A's `SelectionContact`, `ContactKernel`, `ContactWickRadius` and `SelectionSupport` control weights and displacements. No lattice alignment of a positive point is needed. |
| [fourth.tex 5–16](../input/paper/fourth.tex#L5-L16), [field.tex 15–24](../input/paper/field.tex#L15-L24) | [`BubbleScales.window_bound`](PositiveFourth/Limit.lean) | The division-free specialization `CriticalState.hasFourthCumulantBound` and `IsProbeTangent.probe_secondMoment_pos` suffice. Pass the non-strict quantitative inequality to the limit first, then deduce strictness. |
| [field.tex 26–37](../input/paper/field.tex#L26-L37) | [`CriticalState.spin_four_le`](PositiveFourth/Spin.lean), [`hasSum_fourthDeficit_probeFieldLaw`](PositiveFourth/Expansion.lean) | A's `boxExpectation_le_sum_pair` and `tendsto_boxTupleMoment` include coincidences. Tensor sampling and reindexing use absolutely summable series on all ordered quadruples. |
| [field.tex 37](../input/paper/field.tex#L37), [statement.tex 22–25](../input/paper/statement.tex#L22-L25) | [`ProbeMomentsConverge.abs_fourthDeficit_le`, `BubbleScales.strictFourth`](PositiveFourth/Comparison.lean) | A positive envelope dominates the absolute deficit of four signed inputs. A small smooth minorant gives the diagonal result for general nonnegative Schwartz tests. The choice of minorant follows the choice of the limit. |
| [field.tex 39–45](../input/paper/field.tex#L39-L45) | [`fourthDeficit_eq_neg_connected`](PositiveFourth/Deficit.lean), [`FourthTangent.negativeSeparatedFourth`](PositiveFourth/Separation.lean) | B's separated witness and `connectedMoment_four`, together with A's local smooth envelopes, give a strictly negative joint cumulant on nonnegative separated tests. No assertion is made for every disjoint quadruple. |
| [statement.tex 16–22](../input/paper/statement.tex#L16-L22) | [`FourthTangent.changeUnit`](PositiveFourth/Unit.lean), [moment homogeneity](PositiveFourth/UnitMoment.lean), [OS transport](PositiveFourth/UnitOS.lean) | Weak convergence uses B's probe transfer. New proofs transport all moments, the whole OS family and the growth estimate with the same field multiplier. |
| [statement.tex 22](../input/paper/statement.tex#L22) | [`CriticalState.exists_positiveFourth_all_probes`](PositiveFourth/Common.lean), [`CriticalState.exists_strict_fourth_qft_limit`](PositiveFourth.lean) | The quantifier order is fixed in the public types. The existential field unit is supplied on the specified reciprocal grid itself. |

The new inequalities and the common-law theorem are checked directly in Lean. The three [Comparator projections](PositiveFourth/Projection.lean) separately expose the older registered statements. The stronger statement has no registered Comparator target in this version.
