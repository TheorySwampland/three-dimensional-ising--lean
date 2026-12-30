# 三点形状、散度与一般极化的反演律

## 三点形状

[主定理](../output/StressTensor/ThreePoint/Main.lean) `StressTensor.ThreePoint.three_point hP hS` 对任意 `IsPrimary Δ K`、`IsSymmetricTraceless K` 给出 `HasThreePoint Δ K (coefficient Δ K)`。这就是 [v5 (15)](https://github.com/ACACIA0047/research-release/blob/main/manuscript/three-dimensional-ising/stress-tensor/v5/en/paper.tex#L592-L604) 使用一个待定常数的形式。[提取定理](../output/StressTensor/ThreePoint/Extraction.lean)证明该常数唯一，`normalized_iff_eq` 把指定三点式化为 $c=-3\Delta/(8\pi)$。系数取值由[局部 Ward 定标](charge.md)处理。

* [权重](../output/StressTensor/ThreePoint/Weight.lean)除去 $|x-y|^{3-2\Delta}/(|u-x|^3|u-y|^3)$。余下的泛函在相似变换和反演下只变换极化矩阵。
* [有限变换](../output/StressTensor/ThreePoint/Transport.lean)把应力点移到原点。记 $J(x)=x/|x|^2$、$v=J(x-u)$、$w=J(y-u)$。由 [FactorGeometry](../../unique-cft-lean/output/UniqueCFT/Conformal/Radial/FactorGeometry.lean) 的分解，$v,w$ 同时减去 $b$ 且终点非零时，泛函不变。分解中应力点依次经过 $0,b,J(b),0$，两次极化反射恰好抵消。$b=0$ 时直接用恒等映射。以 $b=w-(v-w)$ 得到磁点的反演坐标 $2(v-w),v-w$。无需将核延拓至无穷远处。
* [正交稳定子平均](../output/StressTensor/TwoPoint/Average.lean)作用于参考轴上的线性泛函。任意矩阵先减去三分之一迹乘单位矩阵，再转回 $v-w$ 的方向，即得任意极化矩阵与题面 `threePointTensor` 的收缩。

## 散度反演

[入口](../output/StressTensor/Conservation/Inversion.lean) `StressTensor.Conservation.head_conserved hp hs ht h` 使用初级协变、分离光滑、对称无迹以及平面隔开情形的守恒，推出任意分离构形的首槽守恒。平面隔开情形仍是这个归约的输入。几何部分复用[隔开与平移](../output/StressTensor/Conservation/Isolate/Translate.lean)。

令 $q=x\cdot x$，$P=q\mathbf{1}-2xx^\top$，并固定其余各槽。$F(x)$ 为原构形上的矩阵读数，$G$ 为其余各槽已反演并转动极化后的读数，$C$ 为其余槽的正权重。[混合核的逐项反演](../output/StressTensor/Conservation/Inversion/Kernel.lean)给出
$$
P^\top G(J(x))P=Cq^5F(x).
$$

* [链式法则](../output/StressTensor/Conservation/Inversion/Chain.lean)用 $qJ(x)=x$ 推出 $D J(x)P e_i=e_i$。左边对 $G$ 求导时只剩反演后的散度。
* [多项式修正](../output/StressTensor/Conservation/Inversion/Correction.lean)把两个 $P$ 的导数相加。无迹性消去对角项，对称性把剩下两项合并，系数为 $8+2$，恰好抵消 $q^5$ 的导数。
* [散度公式](../output/StressTensor/Conservation/Inversion/Covariance.lean)给出 $C q^5\operatorname{div} F=P^\top\operatorname{div}G$。非零点的权重严格为正，故可从反演侧传回零散度。此处仅在分离点开邻域内使用逐点等式。

## 检查

在 `output/` 通过 `./check StressTensor/<path>.lean` 逐文件检查。先检查公共依赖 `Sampling`、`TwoPoint/Geometry`、`TwoPoint/Average`、`Conservation/Basic`、`Conservation/Isolate` 和 `Conservation/Isolate/Translate`。

* 三点分支依次为 `ThreePoint/Basic`、`ThreePoint/Weight`、`ThreePoint/Transport`、`ThreePoint/Main`、`ThreePoint/Extraction`、[ThreePoint/Audit](../output/StressTensor/ThreePoint/Audit.lean)。
* 散度分支在 `Conservation/Inversion/` 依次为 `Frame`、`Chain`、`Correction`、`Pullback`、`Covariance`、`Kernel`，再检查 `Conservation/Inversion` 和 [Conservation/Inversion/Audit](../output/StressTensor/Conservation/Inversion/Audit.lean)。

两支均已通过单文件严格检查。两个审计文件列出的九个入口仅使用 `propext`、`Classical.choice` 和 `Quot.sound`。这里没有独立构建上游或运行 Comparator，也没有由此得到实际应力模板的存在性。

## 一般极化的反演律

[初级协变分支的入口](../output/StressTensor/Primary/Cocycle.lean)为 `StressTensor.Primary.inverts_of_axial hs hS ha`。对每个 $k$，输入为对称无迹、$k+1$ 个应力的相似律及[首槽的受限反演律](../output/StressTensor/Primary/Motion.lean)。受限反演只需对 $ee^\top$ 检验，其中 $e$ 为单位向量且平行或垂直于首点。输出为同阶任意极化的反演律。此归约不需要额外光滑性或谱条件，受限反演律本身仍由磁对分支证明。

* [几何](../output/StressTensor/Primary/Cocycle/Geometry.lean)和[反射矩阵](../output/StressTensor/Primary/Cocycle/Rotation.lean)使用 $J(z)=z/|z|^2$ 和 $I_z=\mathbf{1}-2zz^\top/|z|^2$。对非零 $b$，记 $F_b(z)=|b|^2 I_bJ(z)+b$。在 $z\notin\{0,b\}$ 时，$J(F_b(z))-J(b)=J(z-b)$。在这个开集对等式求导，结合距离变换即得 $I_{F_b(z)}I_bI_z=I_{z-b}$。
* [权重](../output/StressTensor/Primary/Cocycle/Weight.lean)和[首槽读数](../output/StressTensor/Primary/Cocycle/Reading.lean)同时处理其余任意个应力与磁点。各槽的矩阵作用和雅可比因子相消后，首槽在 $b$ 处的反演律等价于其余点在反演坐标中同时减去 $b$ 的平移律。
* [三步位移](../output/StressTensor/Primary/Cocycle/Path.lean)对固定单位向量 $e$，取实数 $t$ 避开其余所有点在 $e$ 上的投影。连接 $0,te,b+(t-b\cdot e)e,b$。三个增量依次平行、垂直、平行于 $e$，两个中间点均避开所有插入位置。每一步只用端点的反演恒等式，故无须假定整条线段避开极点。最后用[极化张成性](../output/StressTensor/Primary/Span.lean)把单位方向的二次型提升到全矩阵。

本支先检查 `Primary/Motion`、`Primary/Span` 和 `Conservation/Inversion/Chain`，再按 `Primary/Cocycle/` 下的 `Geometry`、`End`、`Rotation`、`Weight`、`Reading`、`Path` 及 `Primary/Cocycle`、[Primary/Cocycle/Audit](../output/StressTensor/Primary/Cocycle/Audit.lean) 的顺序使用同一单文件入口。六个审计入口均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。

另有[磁对端点](../output/StressTensor/Primary/Cocycle/End.lean)的两个独立公式。在半径 $1/s$ 的点放入半长 $t/s$ 的磁对，$s>0$、$0<t<1$。轴向磁对反演后中心所在半径为 $s/(1-t^2)$，正交磁对为 $s/(1+t^2)$。两种情形的相对半长都仍为 $t$，原两端半径之积乘新半长恰好等于原半长。这使得归一化磁对的权重逐项精确消去。

## 原格报告的后验屏蔽

[局域性原稿 (2) 和 (3)](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261211-conformal-locality/stress/local.md)中的相对误差由 `StressTensor.Local.Screen` 给出。对自然数 $k>0$、实数 $N\ge0$、固定剂量上下界和充分大的 $d,\ell$，取半径 $r+4d\le R\le kd$。任意有限报告集 $D$ 上要求模型剂量 $\mathrm{varianceScale}(\nu,\ell)b_i^2$ 有上界。仅在距两个表面至少 $d$ 的带内全偶格点要求该点属于 $D$ 且剂量有正下界。生成报告的强度 $b'$ 可以不同，只要求剂量有上界。

* [临界态极限](../output/StressTensor/Local/Screen/Limit.lean)在每个自由盒上把后验交叉比界写成无分母的有号协方差界，取开带对数交叉比的逐点下极限。它可测，且对所有内外自旋测试同时有效。开带外的实际报告不进入此误差。
* [衰减](../output/StressTensor/Local/Screen/Decay.lean)借用[有限盒屏蔽](../../unique-cft-lean/output/UniqueCFT/Lattice/ExternalField/Screening.lean)和[变密度 Fatou 引理](../output/StressTensor/Local/Screen/Fatou.lean)。[任意阶矩](../output/StressTensor/Local/Screen/Moment.lean)给任意固定实数 $q\ge1$ 的误差 $e$，在实际 $b'$ 报告律下 $\int e^q\le[C(R/\ell)^{-N}]^q$。[实际同模型版本](../output/StressTensor/Local/Screen/Main.lean)的 `exists_screened` 给 `Screened`，供局部柱消去使用。[两侧互换](../output/StressTensor/Local/Screen/Transfer.lean)的 `exists_relative` 直接交付八阶矩与一致条件期望界。
* [模式扰动](../output/StressTensor/Local/Screen/Perturbation.lean)把两次后验在一层分隔壳上的模式概率之差除以第一次的概率，得到关于两份报告连续的 $\delta$。有限模式概率严格正。由[带权条件核](../output/StressTensor/Local/Screen/Condition.lean)和[壳分离](../output/StressTensor/Local/Screen/Markov.lean)，若测试一侧的有效场相同，则所有该侧有号自旋测试 $F$ 都满足 $E_2 F-E_1 F=E_1[\delta F]$。测试可以在壳内或壳外，共同场允许任意非零值。

本支在 `Local/Screen/` 顺序检查 `Basic`、`Array`、`Finite`、`Thermodynamic`、`Limit`、`Fatou`、`Decay`、`Main`、`Moment`、`Expect`、`Perturbation`、`Condition`、`Markov`、`Transfer` 和 [Audit](../output/StressTensor/Local/Screen/Audit.lean)。依赖本单元的 `Affine/Signal`、`Local/Integral` 和 `Affine/Locality/Posterior`，后者在 `Main` 与 `Expect` 之后、`Markov` 之前检查。十五个审计入口只依赖上述三项标准公理。

## 径向磨光核

[径向种子](../output/StressTensor/Bump/Seed.lean)复用 [Orbit.Seed](../output/StressTensor/Orbit/Seed.lean)。沿第一坐标轴取一个等长向量，利用径向性把原有的上确界范数支撑界提升为欧氏支撑界。归一化缩放的体积指数等于三。为兼容外域实验，[公共核](../output/StressTensor/Bump/Main.lean)先把原种子缩至 $1/8$，再按 $r/2$ 缩放。对每个 $r>0$，
$$
\phi_r(y)=r^{-3}\phi_1(y/r),\qquad
\int\phi_r=1,\qquad
\operatorname{tsupp}\phi_r\subseteq\{y:|y|\le r/16\}.
$$

* `Bump.unit_half` 和 `Bump.unit` 兼容上游 `IsUnitBumpAt`。实际核光滑、非负且对所有正交矩阵不变，包含每个 Householder 反射。`Bump.phi_inner` 在 $r=1$ 给出 $\|p\|_\infty<1/8$。
* [刚体和缩放协变](../output/StressTensor/Bump/Covariance.lean)给出平移、拉回、推前及向量值积分换元。[张量窗](../output/StressTensor/Bump/Tensor.lean)为 $y\mapsto\phi_r(y-x)A$，与 [Mollifier.window](../output/StressTensor/Mollifier/Basic.lean) 在 $A=H(x)$ 时定义相等。
* [交换公式](../output/StressTensor/Bump/Exchange.lean)复用 [Mollifier.Exchange](../output/StressTensor/Mollifier/Exchange.lean) 与 [Mollifier.Limit](../output/StressTensor/Mollifier/Limit.lean)。给定共同支撑邻域上的有限阶估计和线性性，`Bump.tendsto_exchange` 恢复原测试的读数。

## 共同有限阶

[固定紧支的测试空间](../output/StressTensor/Bump/Uniform/Space.lean)由九份实 Schwartz 空间的闭子集实现，允许另外施加无迹条件。完备性复用 `OSReconstruction.SCV.SchwartzComplete`。若每个读数在该支撑上都是线性的、各自有有限阶界，且每个测试的整族读数有界，则 [Baire 论证](../output/StressTensor/Bump/Uniform/Bound.lean)给整个族共同的阶数和常数。若没有共同估计，可选违反第 $n$ 阶界的窗口并重缩放，使其前 $n$ 阶导数都小于等于 $1/(n+1)$。这些窗口在 Schwartz 拓扑趋零，而其读数仍超出 Baire 给出的邻域界。

* [局部极限](../output/StressTensor/Bump/Uniform/Main.lean)和[无迹极限](../output/StressTensor/Bump/Uniform/Trace.lean)从共同紧集上的逐点收敛得到有限阶。线性只需在这个紧集上成立。[尾部加强](../output/StressTensor/Bump/Uniform/Tail.lean)允许每个测试的有界区间起点不同，结论是在共同尾部有同一个阶数和常数。
* [有限采样](../output/StressTensor/Bump/Uniform/Finite.lean)和[实际格点读数](../output/StressTensor/Bump/Uniform/Lattice.lean)均给出任意固定格距、任意强度下的零阶估计，常数可依赖格距。对磁窗仅要求紧支，不要求互离。[逐点收敛](../output/StressTensor/Bump/Uniform/Limit.lean)可选任意非平凡可数生成滤子及变化的两项定标。[积分恢复](../output/StressTensor/Bump/Uniform/Recover.lean)在一致定阶后才延拓局部泛函。
* [移动测试](../output/StressTensor/Bump/Uniform/Moving.lean)允许在共同紧支上每阶导数一致收敛。[同步磨光](../output/StressTensor/Bump/Uniform/Smear.lean)的 `lattice_windows` 因而对磨光半径与格距之间的比例没有要求。所需输入是给定紧集上的逐点收敛，这些定理没有假定或证明最终强版插入已经存在。

本支按 `Bump/Seed`、`Main`、`Covariance`、`Tensor`、`Exchange`，以及 `Bump/Uniform/` 下的 `Space`、`Continuity`、`Perturb`、`Bound`、`Main`、`Trace`、`Finite`、`Lattice`、`Limit`、`Recover`、`Tail`、`Moving`、`Smear` 顺序逐文件检查。依赖同单元的 `Orbit/Seed`、`TwoPoint/Geometry`、`Mollifier`、`Lower/Radial/Local`、`Contact/Test` 和 `Agreement/Expansion`。[首批审计](../output/StressTensor/Bump/Audit.lean)与[收紧种子后的增补审计](../output/StressTensor/Bump/Uniform/Audit.lean)共三十七个入口，均只依赖上述三项标准公理。种子调整后的共享下游增量重编由主端统一调度。

## 反射盒的 Ward 模式

本支使用原题的任意 `IsMagneticCFTLimit ν z μ W Δ` 见证。对反射 $Q$、任意矩阵 $A$ 和任意实增益 $\gamma$，[连续场配对](../output/StressTensor/Local/RotatedMode/Main.lean)先对 [rigid_cosine](../output/StressTensor/Primary/Rotation/Skew.lean) 的测试直线求导，得到正弦与线性场乘积的刚体不变性。再用 [field_ward](../output/StressTensor/Primary/Rotation/Dilation.lean) 和链式法则得到
$$
Q^*\bigl(\operatorname{wardTest}_0(v_A,\varphi)+\gamma\varphi\bigr)
=\operatorname{wardTest}_0(v_{QAQ^\top},Q^*\varphi)+\gamma Q^*\varphi.
$$
[支撑传递](../output/StressTensor/Local/RotatedMode/Geometry.lean)将上确界范数小于 $M$ 的原盒映入两倍盒，且诱导的 $L^2$ 旋转把反射测试精确还原。[反向恒等式](../output/StressTensor/Local/RotatedMode/Box.lean) `reflected_box` 则将支撑条件直接放在反射盒中。

[离散结论](../output/StressTensor/Local/RotatedMode/Sample.lean)的 `sample_limit` 复用 [反射盒补零](../output/StressTensor/Local/Rotated/Sample.lean)与 [报告嵌入](../output/StressTensor/Primary/Rotation/Projection.lean)，在原盒与真实反射内盒上给出所有相位的同一极限。`full_gain_limit` 与 `sample_gain_limit` 对任意常增益给出同一显式值。按 `Local/RotatedMode/` 内的 `Geometry`、`Main`、`Box`、`Sample`、[Audit](../output/StressTensor/Local/RotatedMode/Audit.lean) 逐文件严格检查，九个审计入口只依赖上述三项标准公理。此结论是固定光滑测试的傅里叶模式极限，两份实际后验得分的强收敛仍需另行论证。
