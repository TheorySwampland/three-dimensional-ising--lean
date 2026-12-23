# 原格碰撞估计

[主入口](Main.lean) `StressTensor.Affine.Collision.weighted_bound ν dmax hd` 证明对每个临界态和正的剂量上界，都能先选正数 $δ$，使每个 $0<l≤δ$ 都满足 [WeightedBound](Weight.lean)。给定速度上界和 Lipschitz 常数 $H>0$ 后，存在 $C>0$，对充分大尺度 $s$、任意有限观测域、任意原格信号系数 $b_i^2≤d_{\max}/\mathrm{varianceScale}(ν,s)$ 及任意外部掩膜成立。速度在半径 $ls/2$ 的开盒外为零。令 $D_n(y,t)$ 为[局部报告模型](../Norm/Basic.lean)的第 $n$ 阶磁张量沿一个坐标方向的切线读数，则

$$
\int \Bigl(\sum_t D_n(y,t)^2\Bigr)^2\,dρ(y)
\le \bigl(C\,n!\,16^{-n}\bigr)^2.
$$

求和包含所有有序元组和重复位置。外报告可来自更大的概率空间，模型后验还可乘一个依赖外报告和盒外自旋的 $[0,2]$ 权重，乘后逐报告归一化。取权重为一可直接用于[全域得分控制](../Norm/Main.lean)。

## 证明

* [原稿](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261211-conformal-locality/field/collision.md)的近邻消去由[有限盒](Finite.lean)和[热力学极限](Limit.lean)实现。有限盒中扣除该盒的实际均值，极限后用平移恒等式 `mean_skew` 确认精确反对称。两点无需有整数中点。
* [几何取整](Size.lean)把低于投影阈值的宽度记为成本半径一，实际无场半径取零。[三点分支](Triple.lean)允许重复点。[外部配对](Critical.lean)在[记录原子](Atom.lean)上给出统一有界替换，适用于同一无场盒外的每种报告和标签。
* [连续格胞](../Norm/Spread/Main.lean)把每个站点按其信号系数分配质量。[换元](Tangent.lean)逐项证明微分张量平方和等于连续标签积分。原库的归一化使用 $s/4$，这里步长为一格，速度取 $2v/s$，两项相乘正好给出单位中心差分系数 $v/2$。
* [噪声窗](Window.lean)对错配掩膜和外部权重选择统一小剂量，[单点、双点和三点估计](Channel.lean)供给[原碰撞积分库](../../../../../unique-cft-lean/output/UniqueCFT/Observation/Collision/Bound.lean)的全部条件。[平方积分](Bound.lean)先固定格距再令分离阈值趋零。[倾斜对偶](../Posterior/Coefficient.lean)把报告律的一次矩上界提升到所需二次矩。

## 核验

从本单元的 `output/` 用 `./check StressTensor/Affine/Collision/<name>.lean` 做单文件增量检查。已通过[公理检查](Verify.lean)，五条被查声明均只依赖 `propext`、`Classical.choice`、`Quot.sound`。此结果控制噪声实验的局部导数，未单独构造应力插入或证明其 Ward 恒等式。
