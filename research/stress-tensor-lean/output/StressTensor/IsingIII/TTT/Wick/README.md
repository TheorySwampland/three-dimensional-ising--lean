# 应力的 Wick 归一化

[Structure.lean](Structure.lean) 中的 `scalar_stress_structure` 和 `majorana_stress_structure` 分别给出全分离二点律与三点核。[Decomposition.lean](Decomposition.lean) 中的 `stress_wick_decomposition` 对同一磁场见证及应力实现给出唯一的全局分解。物理定义由 `QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick.Definition` 提供。这些结果只比较分离构形的 Wick 收缩，不涉及碰撞接触项、完整自由场的构造或分解系数的正性。

## 传播子与顶点

记 $S=4\pi$，$r=|x-y|$，$P(A)=(A+A^{\mathsf T})/2-\operatorname{tr}(A)I/3$。所有极化 $A$ 都可以是任意实 $3\times3$ 矩阵。`Word` 记录笛卡尔导数，最外层导数在前。`edge` 分别在两个端点求导。对只依赖 $x-y$ 的传播子，右端每次求导都给一个负号。

* 实标量的传播子为 $G(x,y)=1/(Sr)$。无迹测试下的改进项是 $-\partial_i\partial_j(\phi^2)/8$。与 $\partial_i\phi\,\partial_j\phi$ 合并并收缩 $P(A)_{ij}$ 后，一阶导数分别作用于两条腿的系数为 $3/4$，二阶导数作用于任一条腿的系数各为 $-1/8$。正规序去掉同顶点收缩，二点有两种配对，三角形有八种。
* 两分量 Majorana 场使用 Pauli 矩阵，$D(x,y)=-\gamma\cdot\nabla_xG(x,y)=\gamma\cdot(x-y)/(Sr^3)$。顶点为 $P(A)_{ij}\gamma_i(\partial^{\mathrm{out}}_j-\partial^{\mathrm{in}}_j)/2$，按环的次序乘矩阵后取迹的实部。闭费米环给负号，Majorana 权重另乘 $1/2$。二点取一个环，三点相加两个方向，各带相同的 $-1/2$。顶点的 $1/2$ 与闭环的半权分别计入。

[Propagator.lean](Propagator.lean)、[Vertex.lean](Vertex.lean)、[Pairing.lean](Pairing.lean) 和 [Majorana.lean](Majorana.lean) 给出导数、顶点和配对计算。[Full.lean](Full.lean) 将共用定义接到这些计算。

## 单位与读数

取 $e_3=(0,0,1)$，其 Lean 下标为 `(2 : Fin 3)`。取 $N=\operatorname{diag}(-1/2,-1/2,1)$，$W=\operatorname{diag}(1,-1,0)$。二点位于 $(0,e_3)$，三点位于 $(-e_3,0,e_3)$，三条边长依次为 $1,1,2$。三点读数中的 $8=(1\cdot1\cdot2)^3$ 来自距离，独立于实标量的八种 Wick 配对。每条传播子都有一个 $S^{-1}$，二点与三点分别乘回 $S^2$ 与 $S^3$。

| 场 | $S^2 TT(N,N)$ | $S^2 TT(W,W)$ | $8S^3 TTT(N,N,N)$ | $8S^3 TTT(W,N,W)$ |
| --- | ---: | ---: | ---: | ---: |
| 一个实标量 | $9/4$ | $3$ | $-675/32$ | $-126/32$ |
| 一个 Majorana 场 | $9/4$ | $3$ | $-540/32$ | $-144/32$ |

两种场的二点单位都是 $C_*=3/(2S^2)=3/(32\pi^2)$。记 $I_u=I-2uu^{\mathsf T}/|u|^2$，则 $x\ne y$ 时有
$$
TT(x,y;A,B)=\frac{C_*}{r^6}\operatorname{tr}\bigl(P(A) I_{x-y} P(B) I_{x-y}\bigr).
$$

[Reading.lean](Reading.lean) 给出表中数值。[Axis/Main.lean](Axis/Main.lean) 在五维无迹对称基上逐一核验每种场的 $25$ 个二点和 $125$ 个三点分量。[Scalar/Covariance.lean](Scalar/Covariance.lean) 与 [Spin/Covariance.lean](Spin/Covariance.lean) 从传播子和顶点推出相似变换与反演律。[Transport/Main.lean](Transport/Main.lean) 将轴上恒等式搬到任意分离构形。

## 同一应力的分解

记 $a,b$ 为给定应力的两个三点读数。由两列得到
$$
-32a=675n_B+540n_F,\qquad -32b=126n_B+144n_F.
$$
行列式为 $29160$。[Identification.lean](Identification.lean) 证明任意合法核在所有分离位置与极化上均等于 $n_B$ 倍标量三角与 $n_F$ 倍 Majorana 三角之和。[Coefficient.lean](Coefficient.lean) 从这个全局函数等式恢复唯一系数。对于同一 Ising 应力的二点系数 $C$，[Ward 和式](../Ward/Main.lean) 给出 $n_B+n_F=32\pi^2 C/3=C/C_*$，因此两种单位对二点系数的贡献恰好相加为 $C$。
