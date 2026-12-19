# 磁点碰撞与高阶平移恒等式

[主定理](Main.lean) `Collision.not_vanishes h hK hm` 对任意满足 `IsMagneticCFTLimit` 的磁场、同一场的任意分离矩核 $K$ 和每个 $m\ge 2$ 成立。固定 $z=(1,i,0)$，故 $z\cdot z=0$。记 $D_x=z\cdot\partial_x$。在某个互异构型上，
$$
Q_m K_k=\sum_{j=1}^k D_{x_j}^m K_k\ne0.
$$
[定义](Basic.lean)把 $D^m$ 写成实 Fréchet 导数与 $z^{\otimes m}$ 的复双线性收缩。偶数阶在 $(e_1,0)$ 的[二点值](Even/Main.lean)为 $2\prod_{j=0}^{m-1}(-2\Delta-2j)$。以下取奇数 $m\ge3$。

## 镜差

令 $J(u_1,u_2,u_3)=(u_1,u_2,-u_3)$，$P_t(u)=(p+tu,p-tu,y,w)$。在 $u\ne0$ 且 $p,y,w$ 互异的区域取
$$
F_t=(2t)^{2\Delta-3}\big[K_4(P_t(u))-K_4(P_t(Ju))\big].
$$
同一磁见证[给出](../OPE/Calibration.lean)正应力系数 $C$。[磁对方向差](Fusion/Main.lean)给出紧集上一致收敛 $F_t\to F$，其中 $F$ 是 [profile](Mirror.lean)。两种放置的间距同为 $2t|u|$，所有只依赖间距的项在相减时消去。

## 弱极限

由于 $Jz=z$，对两种放置做[变量替换](Pullback/Local.lean)得到同一个算子
$$
L_t=(tD_p+D_u)^m+(tD_p-D_u)^m+(2t)^m(D_y^m+D_w^m).
$$
作用于 $F_t$ 时，结果是两个原四点 $Q_m K_4$ 之差乘以 $(2t)^{2\Delta-3+m}$。对任意支撑在上述区域内的光滑紧支实测试 $\varphi$，
$$
\lim_{t\downarrow0}t^{-1}\int \varphi L_t F_t
=2m\int\varphi D_u^{m-1}D_p F .
$$
[分部积分](Weak/Parts.lean)把导数全部移至固定测试。两个内点的纯相对导数相消，含至少两个中点导数的项以及外点项在除以 $t$ 后仍带正次幂。因此只用原函数的一致收敛。见[弱极限](Expansion/Main.lean)与[导数对称性](Symmetry/Main.lean)。

## 非零系数

令 $p=0$、$y=e_3$、$w=2e_3$。外点半径不同使[中点导数](Profile/Main.lean)为
$$
D_p F=-\frac{27\Delta^2}{256\pi^2 C}\,u_3(u_1+i u_2)|u|^{1-2\Delta}.
$$
$D_u$ 消去 $u_3$ 和 $u_1+i u_2$ 的导数。取 $u=(1,0,1)$，则[主项](Witness/Main.lean)为
$$
D_u^{m-1}D_p F
=-\frac{27\Delta^2}{256\pi^2 C}
\,(\sqrt2)^{1-2\Delta-2(m-1)}
\prod_{j=0}^{m-2}(1-2\Delta-2j)\ne0
$$
因为 $\Delta>1/2$。于是任意小的参考构型邻域中都存在一个测试使极限非零。[odd_near](Odd.lean) 因此在每个充分小的正尺度上给出一对放置，其中至少一个是分离四点反例。
