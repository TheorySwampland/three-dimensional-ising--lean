# 由正交磁对推出任意磁阶、任意应力阶的初级性

[入口](../output/StressTensor/Primary/Main.lean) · [上游条件](../output/StressTensor/Primary/Basic.lean) · [反演转移](../output/StressTensor/Primary/Axis.lean) · [有限平移](../output/StressTensor/Primary/Cocycle.lean)

## 结论的条件

设 $K$ 为同一组分离混合核，令 $P_r(p,e)$ 为在既有任意 $k$ 个应力与 $m$ 个磁点的配对上加入归一化磁对 $(2r)^{2\Delta}\sigma(p+re)\sigma(p-re)$，减去原配对。全部取 $r\downarrow0$，原有各点相异且与 $p$ 相异。

* `Primary.Fusion Δ K c` 要求每对正交单位方向 $e,f$ 满足 $(P_r(p,e)-P_r(p,f))/r^3\to c\langle (T(p):(ee^\top-ff^\top))\cdots\rangle$，且 $c$ 是所有背景、点和方向共用的非零实数。$c\ne0$ 是单独参数。这是这里需要的剪切投影输入，本分支不将其视为题面公理。
* `Primary.Small Δ K` 只要求 $P_r(0,e)/r\to0$。在[实际模型的连通界](../output/StressTensor/PrimaryShift/Main.lean)中，全格距分离极限和模板条件二阶预测界给出 $O(r^{2\Delta})$，严格的磁维数下界即够。
* 另外使用 $K$ 分离处连续、对称无迹、纯磁切片的共形协变。前两项分别可用 [MovingLimit.regular](../output/StressTensor/Continuity.lean) 与 [symmetric_traceless](../output/StressTensor/Trace.lean)。无需预设联合光滑性、投影余项可微性或径向谱。

## 转移方法

[短证](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261215-stress-under-e/argument.md#已有磁对投影时的初级性短证)在特殊共形无穷小作用下以外磁测试作分部积分。这里使用有限变换和一维比较，直接得到全部应力插入的点核恒等式。

对 $k$ 归纳，磁阶任意。相似变换保持正交，且尺度因子从 $r^3$ 精确取出。张量对称无迹，正交剪切张成所需试验方向，见 [Span](../output/StressTensor/Primary/Span.lean) 与 [Similarity](../output/StressTensor/Primary/Similarity.lean)。

以原点为反演中心，取 $s>0$ 和正交单位向量 $u,v$。源中心 $s^{-1}u$ 的两对点，半径 $s^{-1}t$，方向分别为 $-u$ 和 $v$。直接反演，目标中心分别为 $s_+u,s_-u$，新半径分别为 $s_+t,s_-t$，其中

$$
s_+=\frac{s}{1-t^2},\qquad s_-=\frac{s}{1+t^2}.
$$

目标方向恰为 $u,v$。两磁点的半径乘积正好把新半径换回原半径，因而权因子只余外端。[End](../output/StressTensor/Primary/Cocycle/End.lean) 与 [InvertPair](../output/StressTensor/Primary/InvertPair.lean) 给出这一步的精确恒等式。

在反演后的外端记 $F(s,t)=P_{st}(su,u)$、$G(s,t)=P_{st}(su,v)$。归纳假设与源、目标各自的剪切投影给出下式两端各自的极限。需要证明它们相等。

$$
\lim_{t\downarrow 0}\frac{F(s_+,t)-G(s_-,t)}{t^3}
=
\lim_{t\downarrow 0}\frac{F(s,t)-G(s,t)}{t^3}.
$$

若左极限严格较大，它们随 $s$ 连续，故有开区间和严格正的余量。利用 Baire 定理在一个更小的开区间上统一两个单边界的起用阈值。在第一项用 $s$，第二项用 $s_-$，便得 $F(s_+,t)-F(s_-,t)\ge d t^3$，其中 $d>0$。[Baire](../output/StressTensor/Primary/Baire.lean) 只用正孔径时对 $s$ 的连续性。取区间内固定 $a<b$，令 $q=(b/a)^{1/n}$，$t=\sqrt{(q-1)/(q+1)}$。沿 $a,aq,\ldots,aq^n=b$ 求和，每步间距不超过 $2bt^2$，故

$$
\frac{F(b,t)-F(a,t)}{t}\ge\frac{d(b-a)}{2b}.
$$

这与两个固定端点处的 `Small` 矛盾。反向对 $-F,-G$ 同理。[Step](../output/StressTensor/Primary/Step.lean) 此处没有用一致小余量。

以上先得到法向与切向之差的反演公式。无迹性给出法向和切向各自的二次型读数。[Cocycle](../output/StressTensor/Primary/Cocycle.lean) 在以该应力点为原点的反演坐标下，把任意平移拆成两次轴向平移和中间的横向平移，避开余下所有点的有限禁集。这样得到任意极化的反演变换，并完成下一阶归纳。

## 从面剪切推广到任意正交方向

[Frame](../output/StressTensor/Primary/Frame.lean) 用两次 Householder 反射把 $(e_0+e_1)/\sqrt2,(e_0-e_1)/\sqrt2$ 送到任意有序正交单位向量对。第二次反射固定第一个向量。对两边同时反射协变的读数，只需核对这两个面对角向量。

[Householder](../output/StressTensor/Primary/Householder.lean) 从自旋二张量的无穷小旋转作用出发，让极化与态分别正转和反转，沿整个轨道的导数抵消。结合坐标反射便得到任意反射的协变。[Unique](../output/StressTensor/Primary/Frame/Unique.lean) 证明取转置不变的反射协变线性读数 $W$ 由 $W(E_{01})$ 唯一确定至迹项。若 $W(E_{01})=u$ 为指定的三维剪切初级态，则 $W(A)=S_u(A)+\operatorname{tr}(A)W(I)/3$，其中 $S_u$ 是该态生成的自旋二张量收缩。

## 融合系数的符号

[Sign](../output/StressTensor/Sign/Main.lean) 把外应力放在 $e_2$，极化取 $H=\operatorname{diag}(1,-1,0)$。原点两侧的磁点分别取 $\pm r e_0$ 和 $\pm r e_1$。若三点函数系数为 $d$，则对任意 $r>0$ 两组归一化磁对之差除以 $r^3$ 恰为 $16d/(1+r^2)^3$。原点应力和外应力的二点读数则为 $2C$。由同一核上的融合极限得到 $cC=8d$。

代入题面 $d=-3\Delta/(8\pi)$ 得 $cC=-3\Delta/\pi$。因此 $\Delta>0$ 且 $C>0$ 时，$c<0$，无需先知格点定标常数为正。此步使用已归一化的三点式，不替代上游融合极限与 Ward 定标的证明。

## 从原格读数得到两个正定标

[Positive](../output/StressTensor/Sign/Positive.lean) 的 `Sign.positive` 只用同一核的分离极限、题面三点式和 $\Delta>0$。无需先知任一分量非零。把应力点放在 $e_2$，取磁点 $\pm x$，并比较下表每行的两种位置。

| 极化 | 第一组 $x$ | 第二组 $x$ | 三点张量的两个收缩 |
| --- | --- | --- | --- |
| $\operatorname{diag}(1,-1,0)$ | $e_0$ | $e_1$ | $1,-1$ |
| $E_{01}$ | $e_0+e_1$ | $e_0-e_1$ | $1/2,-1/2$ |

三点式的径向因子为正，系数严格负，各行第一组极限严格小于第二组。因此对充分大的整数 $n$，在格距 $1/n$ 的精确代表上有同样严格不等式。[Reading](../output/StressTensor/Sign/Reading.lean) 将两组读数之差写成 $-n^3 z(1/n)^2 B_n/\ell_i$。其中 $B_n$ 是[轴向比较](../output/StressTensor/Route/Axial.lean)或[面比较](../output/StressTensor/Route/Face.lean)在两平面 $n,0$、两长度 $0,n$ 的非负配对。左侧严格负，故 $\ell_i>0$。这里只用整数子列判断固定常数的符号，未把全格距极限缩为子列。`Sign.positive_of_stress` 以磁见证和原应力性质直接给出这两个结论。

## 任意重叠磁窗的旋转与标量响应

[Rotation](../output/StressTensor/Primary/Rotation/Main.lean) 从原磁见证直接证明 `skew_vanishes` 和 `dilation_vanishes`，可分别用于 [Ward.Cancellation](../output/StressTensor/Ward/Balance.lean) 的反对称项和标量项。实际观测域是半径 $\lfloor C/a\rfloor$ 的盒，$C\ge 1$，单元边长取最近正奇数 $s\sim h/a$。先在每个 $0<h<1$ 上沿全正实格距 $a\downarrow0$ 取极限，再取 $h\downarrow0$。不要求磁极限有幂速。

* [Limit](../output/StressTensor/Primary/Rotation/Limit.lean) 以紧集上一致余项和正二点比较，把同律曲线的余弦观测导数化为正弦配对。反对称矩阵 $A$ 使用 $x\mapsto\exp(-tA)x$，单位矩阵使用 $f(x)\mapsto e^{(\Delta-3)t}f(e^{-t}x)$。后者的增益正是 $\Delta$，抵消磁场的伸缩权重。由 [Mode](../output/StressTensor/Primary/Rotation/Mode.lean) 得实际格点的每个平滑内支撑 Fourier 模式趋零。
* [Amplitude](../output/StressTensor/Primary/Rotation/Amplitude.lean) 用常数增益下 $n$ 阶张量导数等于原张量的 $n$ 倍，比较四倍信号的正级数。[Gain](../output/StressTensor/Primary/Rotation/Gain.lean) 合并未微分密度的正、逆矩与位移得分界，统一控制任意截取子盒和任意掩膜下的得分二次矩。
* [Integral](../output/StressTensor/Primary/Rotation/Integral.lean) 先对两个独立高斯报告按可见掩膜逐坐标交换。得分只读第一路，磁窗 Wick 多项式读两路拼接，保留任意碰撞。[Wave](../output/StressTensor/Primary/Rotation/Wave.lean) 把跨网格投影读数化成第一路 Fourier 模式和模至多一的因子。[Pairing](../output/StressTensor/Primary/Rotation/Pairing.lean) 与 [Observation](../output/StressTensor/Primary/Rotation/Observation.lean) 用两种密度的强收敛和多项式四次矩收敛把弱零传给实际配对。
* [Fixed](../output/StressTensor/Primary/Rotation/Fixed.lean) 对每个趋零格距序列，先让偏置与前驱掩膜任意变化，再选子列使其稳定。最大读数也有趋零子列，故大小统一趋零。[Linear](../output/StressTensor/Primary/Rotation/Linear.lean) 用平移的已证界将原点移到实际中心。三个反对称基与带增益的单位矩阵即覆盖两类项。全程保留任意有限磁阶。

## 固定相对宽度的镜射整窗

[Transfer](../output/StressTensor/Local/RotatedWindow/Transfer.lean) 的 `Matched.transfer` 用两族中心的共同极限比较取向不同的整窗。宽度满足 $s_n/R_n\to\delta>0$。设 $U$ 是 Householder 镜射。对每个连续中心 $y$，用趋于 $y$ 和 $Uy$ 的两族格点分别求局部极限。先选标准最近格点，再固定一侧为标准序列，用另一侧的任意子列比较，得到两个极限函数 $G(y)$ 与 $G(Uy)$。径向权重在镜射下不变，支撑外两侧都最终为零。[Riemann 求和](../output/StressTensor/Lower/Window/Grid.lean)给出的两个积分各带 $\delta^{-3}$，由镜射保体积得到相同极限。全程无需把旋转格点视为原格点。

[Geometry](../output/StressTensor/Local/RotatedWindow/Geometry.lean) 从 $\delta M<1/16$ 与单位窗内外支撑给两个中心共用的截断半径。[Cut](../output/StressTensor/Local/RotatedWindow/Cut.lean) 用有限格的精确平移不变性把观测中心移回原点。[Bare](../output/StressTensor/Local/RotatedWindow/Bare.lean) 中未插入得分的两侧余弦积分均趋于原磁见证的 `fieldCosine μ f`。

[整窗入口](../output/StressTensor/Local/RotatedWindow/Main.lean) 的 `Local.RotatedWindow.cosine h` 直接应用[单中心余弦同限](../output/StressTensor/Local/Rotated/Main.lean)，只需原磁场见证即可给出 [FixedCosine](../output/StressTensor/Native/Rational/Limit/Combine.lean)。其固定相对宽度为任意正数，只受原窗口支撑限制。后续宽度再趋零由 `Native.Rational.Limit.of_frames` 处理。

## 检查

[Primary](../output/StressTensor/Primary/Audit.lean)、[Frame](../output/StressTensor/Primary/Frame/Audit.lean)、[Sign](../output/StressTensor/Sign/Audit.lean)、[Rotation](../output/StressTensor/Primary/Rotation/Audit.lean) 和 [RotatedWindow](../output/StressTensor/Local/RotatedWindow/Audit.lean) 的审计文件均用本单元增量入口通过检查。所列定理的公理依赖均为 `propext`、`Classical.choice`、`Quot.sound`。整窗审计另以 `example` 核实整窗结论可直接满足 `FixedCosine`。
