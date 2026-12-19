# 高自旋初级流

[全体版](Main.lean) `primary_zero h p ha ℓ hℓ J hs ht hc hp` 固定原磁见证、归一化测试与消失网格。只给 $\ell\ge3$、张量对称无迹、保向旋转协变及逐分量能量 $\ell+1$ 的初级性，即得 $J=0$。[翻号偶版](Zero.lean) 在旋转协变之后保留全分量翻号偶假设。全体版由[奇部排除](../RadialSpin/Intrinsic/Spin.lean)得到这个假设。

## 单点常荷

令 $m=\ell-1$。[径向常荷态](../RadialSpin/Odd/Rank/Charge/Main.lean) $Q$ 的能量为 $\Delta+m$。同一个张量族记录所有允许的截断和半径。[行列式估计](Lowest/Determinant.lean)使能量 $\Delta$ 的空间由单磁态张成。[逐层分解](Level.lean)给出能量 $\Delta+m$ 的态是有序磁导数的线性组合加上角频率绝对值严格小于 $m$ 的态。

把物理角度的第 $m$ 个傅里叶系数作用于一个[笛卡尔分量](Coefficient.lean)。[旋转矩阵的最高频率](Frequency/Main.lean)分解成两个圆极化的乘积。共轭极化互差一次半周旋转，所以[同一个实数](Polar.lean) $c$ 对任意外部读数 $F$ 与任意 $z\cdot z=0$ 成立，
$$
\sum_I z^I F(Q_I)=c\sum_I z^I F(\partial_I\sigma).
$$
若左端恒零，[角动量平方的本征值](Detection/Main.lean)迫使 $Q=0$。

## 全局求和

[平移、放缩](Charge.lean)将每枚磁点的局域通量写成这个态的读数。[外通量](Exterior/Main.lean)由守恒与次数大于二而消失。对每个标记点，其余磁插入组成在邻域内保持固定的外部读数，因此[任意阶微分](Derivative/Main.lean)给出原核的槽导数。[归一化](Equation.lean)对所有槽相同。若 $c\ne0$，[全局恒等式](Global.lean)给出
$$
\sum_j(z\cdot\partial_{x_j})^m K_k(x)=0
$$
对全部互异构型成立，与[两点或四点反例](../Collision/Main.lean)矛盾。

## 线性荷

[两次球反演和一次平移](Kelvin/Main.lean)在整个环带上搬运同一外部读数。[反射对](Frame/Main.lean)由保向旋转确定。[截断换元](Change/Main.lean)后保留每个自由指标的逆长度因子与旋转矩阵。对该恒等式在零参数处[求导](Variation/Main.lean)，与一阶矩张量自身收缩。[平方和](Linear/Main.lean)迫使坐标指标与每个自由指标的交换差为零。故[反对称线性荷](Special.lean)消失，再由[应力扩张荷](../RadialSpin/Odd/Rank/Visibility.lean)得到 $J=0$。
