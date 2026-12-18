# 径向初级态的酉界

[主入口](Main.lean) · [阈值张量](Tensor.lean) · [实际坐标系](Frame.lean) · [极化内积](Pair.lean) · [分离球壳](Shell.lean) · [公理检查](Verify.lean)

令 `hμ : IsSubsequentialScalingLimit ν p m μ`、`hcf : IsConformalField μ Δ`。全部结论均关于这条实际 Ising 磁切线的径向空间，无需假定额外的角动量谱。

* `strict_J hμ hcf hd u hu` 说明任意正径向能量 $d$ 的非零初级态满足 $\|J_{01}u\|<d\|u\|$。旋转参数 `turn` 是物理转角的一半，$J$ 取参数导数的一半。
* `sector_mode_bound hμ hcf hm hx h` 说明带[双镜剪切对称性](../Shear/Sector.lean)的非零本征向量满足 $d\ge 3$。对 $d\le3$ 的这类向量，已有的磁偶和中心反演判据先证明其为初级态。此结论已用于[实际外预测幂界](../Shear/Main.lean)。
* 若 $d=3$，则 `frame hμ hcf h hm` 给出 $3\times3$ 矩阵值初级态，对称、无迹、$T_{01}=u$，且每列三个一阶后裔之和为零。后一个等式在径向 Hilbert 空间成立。将它传给任意分离核需要这些核与该向量的局部插入相符。
* `contractTensor_pair` 和 `contractTensor_mixed_pair` 对任意两个剪切态 $u,v$ 及对称无迹极化 $A,B$ 给出 $\langle T_u(A),T_v(B)\rangle=2\langle u,v\rangle A:B$。它们不要求三次幂的谱子空间为一维。本分支不证明该空间内有非零向量，也不证明它是一维的。
* [分离球壳的配对](Shell.lean)将径向内积、[反射协变](../Primary/Householder.lean)、[单分量唯一性](../Primary/Frame/Unique.lean)与[外部投影的内积](../Native/Pair.lean)结合。若给定两个原生响应 $P,Q$，两处投影半径之和不超过中心距离，极化均对称无迹，则 `Native.Response.stress_mixed_pair` 给出题面的反演矩阵形式，系数为 $2\langle P.W(\mathrm{face}),Q.W(\mathrm{face})\rangle$。同一响应时由 `stress_pair` 得到 $2\lVert P.W(\mathrm{face})\rVert^2$。

## 证明

[一级 Gram](Gram.lean)从径向初级核的同轴和横向公式出发，严格求出三个一阶位移的 Gram 型。利用[有限维性](Finite.lean)与[旋转导数](Turn/Derivative.lean)，其三个实反对称生成元 $X=J_{01},Y=J_{02},Z=J_{12}$ 满足[交换子](Turn.lean) $[X,Y]=Z,[Y,Z]=X,[Z,X]=Y$。令

$$
C=-X^2-Y^2-Z^2,\qquad
L=\begin{pmatrix}0&X&Y\\-X&0&Z\\-Y&-Z&0\end{pmatrix}.
$$

在三元向量空间的内积取各分量内积之和。$L$ 自伴，$d+L$ 半正定。先将第三分量视作自由变量，[零向量判据](Strict.lean)说明若 $\|Xu\|\ge d\|u\|$，则 $dYu+ZXu=0$ 及 $YXu-dZu=0$，与 $[Y,Z]=X$ 在 $u,Xu$ 上的配对矛盾。由此获得任意 $d>0$ 的严格角速度界。

对于 $d\le3$，[三次恒等式](Casimir.lean)为 $(L+1)(L^2+L-C)=0$，其中 $C$ 逐分量作用。用 $P=(L+1)(L-2)$ 作用于三个坐标方向的 $u$，再将一级 Gram 型求和。[向量指标上的迹](Trace.lean)给出

$$
(3-d)\sum_i\|P(e_i u)\|^2\le 36\|u\|^2-\|Cu\|^2.
$$

当 $d<3$、$u\ne0$ 时有 $\langle Cu,u\rangle<6\|u\|^2$。若等号，则所有 $P(e_i u)$ 同时为零，但 $P$ 的向量指标迹为 $2C-6$，与等号不相容。再将[平方和](Speed.lean)

$$
\|X^2u+4u\|^2+\|2Yu-ZXu\|^2+\|2Zu+YXu\|^2
=4\langle Cu,u\rangle+\langle CXu,Xu\rangle+16\|u\|^2-16\|Xu\|^2
$$

同上述不等式合并，得到 $\|Xu\|<2\|u\|$。双镜剪切在四分之一转下变号。[二分弦长](Chord.lean)给反向界，排除 $d<3$。

当 $d=3$ 时三个平方同时为零，且 $Cu=6u$。[另两个平面的半转](Half.lean)及[等号条件](Endpoint.lean)进一步给出 $Y^2u=Z^2u=-u$。据此[构造张量](Tensor.lean)，取 $T_{02}=Zu$、$T_{12}=Yu$，对角由 $T_{11}-T_{00}=Xu$、$T_{22}-T_{00}=YZu$ 和迹零唯一确定。三行的三倍分别是 $P(e_1u),P(e_0u),P(e_0Zu)$，都在 $L+3$ 的核内，因此相应的后裔散度向量为零。[坐标反射](Coordinate.lean)与[转动生成元](Action.lean)逐分量给出张量作用。任意方向反射见 [Primary.Householder](../Primary/Householder.lean)。[不同剪切态的内积](Cross.lean)由三个生成元平方的不同本征值及其反对称性直接计算。

## 核验

在 `output/` 内通过 `./check StressTensor/Unitarity/<name>.lean` 逐文件编译，依赖次序按各文件导入。主证明的代数线为 `Casimir → Trace → Speed → Strict`，径向作用线为 `Basic`、`Finite`、`Gram`、`Chord`、`Turn` 及其子模块。两线合到 `Realization → Main`。等号分支接 `Half → Endpoint → Tensor`，再由 `Action`、`Contract`、`Coordinate`、`Cross`、`Pair` 和 `Frame` 组合。后者另需 [Shear.Turn](../Shear/Turn.lean)。[Verify](Verify.lean) 所核的二十四个入口仅依赖 `propext`、`Classical.choice`、`Quot.sound`。
