# 强壳收敛

Lacia 在 `output/StressTensor/Kernel/` 中实现了磁场核收敛与壳投影的强收敛。沿用冻结的 UniqueCFT、原比较器定义和本单元的 KernelGerm、KernelScale。只用本单元 `output/./check StressTensor/Kernel/<name>.lean` 增量检查，各模块通过，`Verify.lean` 核对十二个主要定理只依赖 `propext`、`Classical.choice`、`Quot.sound`。

* `Weak`、`Compact` 对有界内端抽取弱极限，并用联合密度的强收敛得到外端预测的强收敛。
* `Density` 用两端 GermLimit、原有转移引理和独立乘积上的有限张量逼近控制任意两端的核。 `Cylinder` 为 KernelGerm 的远程柱函数识别提供正交性引理。
* `Geometry`、`Sensor` 构造移动格心的内盒和含第一外壳的截断外域，用磁场局部报告与极限投影连续性核对两个端点的条件。
* `Lift`、`Conditional`、`Layer` 用格上 Markov 投影把第一壳、外域和嵌套预测联系起来。 `Transfer` 的 `Cubic.layers` 只需要内壳预测的有界性与弱收敛，允许原读数本身的方差增长。 `Main.cubic` 在任意 Realization 和尺度协变假设下提供统一的 Cubic 结论。
* `Witness`、`Remote` 的 `ExteriorTests.strong` 从外部磁场柱函数配对和预测范数有界性得到强收敛。 `Actual.realization` 对任意题面给定的磁场见证给出一个固定的磁场单位变换，任意消失网格都有子列耦合，任意该耦合有 Cubic。 `witness_projection` 把归一化磁场投影换回原见证。
* `Finite`、`Shape`、`Shape/Limit` 从外部连续对偶形式的逐方向最终有界性选一条适用于所有张量和外部测试的弱收敛子列。 `extract_shape` 进一步在傅里叶测试上的对称性误差趋零时获得 `Native.Shape`，利用奇平方和整数法向的有理反射稠密性使镜面对称扩展到全部法向。

对应原手稿 [fixed (5)](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261212-ising-trace-ward/fixed.md) 和 [kernel](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261211-tangent-uniqueness/box/kernel.md)。应力读数自身的壳范数估计和远程配对还需要从模型推出。本组磁场引理本身没有证明应力总命题。

# 错配后验

在 `output/StressTensor/Affine/Posterior/`，Lacia 继续处理具有不同输入和模型掩膜的局部读数。理论来源包括 [小窗条件似然](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261211-conformal-locality/field/density.md) 与既有 `UniqueCFT.Lattice.Overlap`、`StressTensor.Local.Screen`。

* `Dose.choose_dose` 先固定小的局域剂量阈值，再按截断半径缩小后实际需要的更大直径确定测试信号阈值。这样正负矩控制允许任意实测试半径 1 ≤ k ≤ s，并不要求外域体积有界。
* `Array` 和 `Finite.finite_moments` 在自由有限盒逐点使用原有 `moments_of_nearby_input`。 `Fatou`、`Limit.transfer` 对随自由盒增长同时改变的外部报告律和条件似然取极限。负次幂的极限由点态严格正保证。
* `Main.moments` 适用任意实 p ≥ 1 的两个符号，允许信号叠在已有读数的位置上。 `small_dose` 和 `mask_moments` 分别是碰撞和局域速度估计用的两个特例。 `Order.mask_order` 允许物理输入和模型分母分别选择不同矩次。
* `Weighted.reweight` 对一般投影实现和有界外权重给出二次矩。 `TiltBase`、`Tilt.window` 允许在外部报告概率上乘 L² 范数至多 2 的概率密度，两个条件独立副本共用该密度，辅助剂量折半，双符号矩上界变为 2√K。
* `Dual.dual_square_sharp` 用非负 X 的倾斜密度 (t + X)/(t + E[X])，t 为 X 的 L² 范数，通过恒等式 E[(t + X)X] = t(t + E[X]) 无常数损失地从所有倾斜律的一阶矩还原原律的二阶矩。 `Coefficient.coefficient_of_tilt` 直接输出指定的 `Norm.CoefficientBound`。
* `Spread.spread_dose` 处理任意宽度，包括小于一个格胞的测试窗。 `Separation.derivative_square` 在网格固定时按原导数的平方作可积上盖，把切去对角线的估计恢复到不截断积分。
* `Regime.small_regime` 在选择速度上界之前固定所有足够小的物理补丁，按标签数给出 n! (1/16)ⁿ 衰减。

`output/./check StressTensor/Affine/Posterior/Verify.lean` 检查以上十四个关键定理均只用 Lean 标准三公理。原有窗口几何、碰撞分解和全局拼合仍由相应分支负责。

# 双尺度

`output/StressTensor/Unit/Ratio/` 处理单通道幂界的误差。R 趋向无穷时先固定 h，最后让 h 从右侧趋零。 `Basic` 的 `Estimate` 保留上界的全量词。 `Power` 将 R³ 倍的误差分成 h 的两个正次幂与固定 h 下的 s^(-τ) 项。 `Limit` 使用 `Filter.curry` 组合两个单侧极限，保留格距阈值对 h 的依赖。 `Main.channel` 接 `Contact.coarse` 和实际通道的原环预测误差，输出指定模板在任意固定物理半径下的双层 Eventually。`mesh_channel` 是 a = R⁻¹ 变量下的趋零形式。这些定理要求上游归一化幂界 `ChannelEstimate`。

`Shrink` 额外给出物理半径 h^η 时的 `Estimate.shrinking`。 `choose_shrink` 从同一严格余量选取与通道无关的 η > 0，使 δ − (ω + η)(3 + δ) 和 ω(N − 3) − 3η 同时为正。

`output/./check StressTensor/Unit/Ratio/Verify.lean` 的八项核对只列出 Lean 标准三公理。
