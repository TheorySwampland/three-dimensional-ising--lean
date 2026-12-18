# 有号高斯似然的四阶矩

对任意有限指标集、任意实权重 $p_i$ 和任意有限维实内积空间中的信号 $S_i$，在标准高斯 $Y$ 下记

$$
D_{p,S}(Y)=\sum_i p_i\exp(\langle S_i,Y\rangle-\|S_i\|^2/2).
$$

[主入口](Main.lean)的 `density_fourth` 证明四次幂可积及 $\mathbb E D_{p,S}^4\le (\mathbb E D_{p,\sqrt3 S}^2)^2$。`density_difference_fourth` 允许两个不同指标集、任意符号的两组权重和信号，取两密度之差。这个形式由[导数端](../Norm/Fourth.lean)用于差商极限。

[核分解](Kernel.lean)复用 `UniqueCFT.Observation.Mixture`，由密度平方的积分非负获得 $G_{ij}=\exp\langle S_i,S_j\rangle$ 半正定。Mathlib 的 `Matrix.posSemidef_iff_eq_sum_vecMulVec` 提供有限 Gram 分解 $G_{ij}=v_i\cdot v_j$。令 $H=\sum_i p_i v_i^{\otimes 3}$，$B_{ab,cd}=\sum_k H_{abk}H_{cdk}$。[四点图](Tetrahedron.lean)把六个边因子的和重排为 $\sum_{abcd}B_{ab,cd}B_{ac,bd}$。[换位与 Cauchy–Schwarz](Graph.lean)依次给出上界 $\sum_{abcd}B_{ab,cd}^2\le(\operatorname{tr}B)^2$，其中 $\operatorname{tr}B=\sum_{ij}p_ip_jG_{ij}^3$。整个论证不使用非负权重假设。

在 `output/` 逐文件运行 `./check StressTensor/Affine/Chaos/<name>.lean`，次序为 `Graph`、`Tetrahedron`、`Kernel`、`Main`、[Verify](Verify.lean)。四个核验入口均只列标准三项公理。
