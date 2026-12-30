# 应力二点形状与分离守恒

[原生窗口与球面读数](native.md)记录从仿射格实验构造候选应力和读取两种极化的独立路径。下文二点形状与守恒只使用已经具有相应分离性质的核。

## 二点形状

[主入口](../output/StressTensor/TwoPoint/Main.lean) `StressTensor.TwoPoint.exists_formula hp` 只需 `hp : IsPrimary Δ K`。多线性已包含在 `MixedKernel` 的类型中。输出为同一个实数 $C$ 对全部非零位移和对称无迹测试成立的 [v5 (14)](https://github.com/ACACIA0047/research-release/blob/main/manuscript/three-dimensional-ising/stress-tensor/v5/en/paper.tex#L589-L595)。更一般的 `formula` 接受任意 $x\ne y$，只要求第一极化矩阵对称、第二极化矩阵无迹。系数正性由[反射正性分支](reflection.md)处理。[移动格点](../output/StressTensor/Moving.lean)的 `MovingLimit.stress_pair` 将形状和移动收敛合并。

* [参考配对](../output/StressTensor/TwoPoint/Pair.lean)取 $e=(1,0,0)$，记 $R_v=I-2vv^\top/|v|^2$，定义 $H(A,B)=K(0,e;A,R_eBR_e)$。
* [稳定子平均](../output/StressTensor/TwoPoint/Average.lean)对 $B$ 作两条横轴的独立变号，再交换横轴。由无迹性，$H(ee^\top,B)=C B_{00}$，其中 $C=H(ee^\top,\operatorname{diag}(2,-1,-1))/2$。
* [有限反演](../output/StressTensor/TwoPoint/Orbit.lean)取单位向量 $u\ne e$，置 $x=u-e$、$y=R_e x$，于是 $R_x e=u$，$|x|=|y|$ 且 $y-x=|x|^2e$。这两个点反演后正相差 $e$。相似变换和反演的权重相消，故 $H(R_x A R_x,R_x B R_x)=H(A,B)$。只用有限且互异的插入点。
* [秩一展开](../output/StressTensor/TwoPoint/Span.lean)先将轴向恒等式推广到 $uu^\top$，再以三个坐标轴与三条面对角线的二次张量张成实对称矩阵。最后复用 [Ising II 的正交方向引理](../../unique-cft-lean/output/UniqueCFT/Field/TwoPointGeometry.lean)，旋转并伸缩至所求位移。

## 守恒

[主入口](../output/StressTensor/Conservation/Main.lean) `StressTensor.Conservation.conserved hl hp hs ht` 的输入依次为同一核上的 `HasSeparatedLimit`、`IsPrimary`、`IsSmoothOffDiagonal` 和 `IsSymmetricTraceless`。结论是原题的 `IsConserved K`，涵盖任意混合阶数、任意应力槽。无迹对称性也可以从[格点收敛](../output/StressTensor/Trace.lean)得到。

* [任意极化的二点读数](../output/StressTensor/Conservation/Polarization.lean)将第二矩阵投到对称无迹部分 $B^\circ$，第一极化取单元矩阵 $E_{db}$。[微分](../output/StressTensor/Conservation/Differential.lean)沿 $r=y-x$ 的路径 $r-t e_d$ 展开反演矩阵及权重。对指标 $d$ 求和后，除去 $2 C/|r|^8$，只剩
    $$
    \sum_{ij} B^\circ_{ij}\big(-r_i (R_r)_{bj}+(R_r)_{bi}r_j+\delta_{ij}r_b\big).
    $$
    [两个消去](../output/StressTensor/Conservation/Cancellation.lean)分别来自对称性和无迹性。[横向导数](../output/StressTensor/Conservation/Transverse.lean) `tt_transverse hp ht` 用显式二点式保证可微性。
* [平面隔开](../output/StressTensor/Conservation/Packet.lean)以反射内积控制单应力差商，把零散度传到另一侧的任意有限乘积。其反射范数涉及两个独立变量的混合差商。
* [隔开几何](../output/StressTensor/Conservation/Isolate.lean)把任意指定点移至反演极点近旁，经反演和平移将其单独置于负时间。[散度反演](three-point.md#散度反演)传回首槽的零散度。[槽置换](../output/StressTensor/Conservation/Order.lean)从逐格置换不变和相同分离极限推出核在邻域内的重排恒等式，最后得到任意槽的结论。

## 径向引理

* [固定能量有限维](../output/StressTensor/Unitarity/Finite.lean)将初级态空间嵌入时间一的伸缩算子特征空间，复用 [finite_level](../../unique-cft-lean/output/UniqueCFT/Conformal/Radial/Level.lean)。`prim_finite_of_scale` 只需方差归一化的子列极限和同一律的尺度协变。
* [方向线性](../output/StressTensor/Unitarity/Finite/Direction.lean)对任意径向模态成立。把移动中心差商写成半径 $1/2$ 的球传递作用于原点差商，用压缩性和强连续性令中心回到零，再由极限唯一性证明方向可加。数乘从单变量链式法则得到。
* [反对称算子极值](../output/StressTensor/Unitarity/Finite/Maximum.lean)在非平凡有限维实内积空间上取最大化 $\|Xu\|$ 的单位向量。由反对称性和算子界，$\|X^2u+\|Xu\|^2u\|^2\le0$。

## 初级态角频

[有限展开](../output/StressTensor/Unitarity/Finite/Fourier.lean) `StressTensor.Unitarity.turn_fourier hμ hcf hd u F` 取任意 $d>0$、初级向量 $u$ 和连续实线性泛函 $F$。使用[角速度严格界](../output/StressTensor/Unitarity/Main.lean) `strict_J` 后，在第一、第二坐标组成的平面上得到
$$
F(\mathrm{turn}(t/2)u)=\sum_{k\in\mathbb Z,\ |k|<d} c_k e^{ikt}.
$$
原仓 `turn` 的参数为物理角度的一半。[角度换算](../output/StressTensor/Unitarity/Finite/RealAngle.lean)核对了周期 $2\pi$ 和物理角速度。

[轨道公式](../output/StressTensor/Unitarity/Finite/Rotation.lean)对有限维正交圆作用 $U$ 的反对称生成元 $X$ 使用实对称算子 $X^2$ 的正交特征基。对每个单位特征向量 $v$，令 $m=\|Xv\|$。若 $m=0$，轨道恒定。若 $m>0$，则 $X^2 v=-m^2v$，而 $m\cos(mt)U(t)v-\sin(mt)U(t)Xv$ 导数为零。由此得到正弦、余弦展开，再用一整圈后回到 $v$ 证明 $m$ 为整数。[频带合并](../output/StressTensor/Unitarity/Finite/Band.lean)允许正、负频率重合于零。由 `turn_band` 可向[径向模态的归纳证明](../output/StressTensor/Separation/Spectrum.lean)提供每个能量的固定共同频带。

## 核验

在 `output/` 通过 `./check StressTensor/<path>.lean` 按导入顺序逐文件检查。二点分支依次为 `TwoPoint/Geometry`、`Average`、`Pair`、`Orbit`、`Span`、`Main`。守恒分支先检查 `Conservation/Basic`、`Polarization`、`Differential`、`Cancellation`、`Transverse` 及协作分支 `Order`、`Packet`、`Inversion`，再检查 `Conservation/Main`。角频分支先检查 `Unitarity/Finite` 和 `Unitarity/Main` 所需依赖，再按 `Rotation`、`Band`、`RealAngle`、`Fourier` 顺序检查 `Unitarity/Finite/` 下的文件。

[二点审计](../output/StressTensor/TwoPoint/Verify.lean)、[守恒审计](../output/StressTensor/Conservation/Verify.lean)、[径向审计](../output/StressTensor/Unitarity/Finite/Verify.lean)列出的十六个定理仅使用 `propext`、`Classical.choice`、`Quot.sound`。上述结论均已通过严格单文件检查。尚需从模型构造满足其前提的同一应力插入，原题包装和 Comparator 核验另由主端统筹。
