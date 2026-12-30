# 分离相容性与单次重叠插入

以下结论位于 `StressTensor.Agreement`。题面采用[单次插入与分离相容性](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/QFTModel/Ising3D/QuantumFieldTheory/StressTensor/Definition/Ward.lean)。所有极限均沿全正实格距。下列路线各有自己的前提。

## 分离测试

* [Main](../output/StressTensor/Agreement/Main.lean) 的 `of_moving hsm hm` 从 `HasSmearedLimit ν z ℓ T` 和 `MovingLimit ν z ℓ T.kernel` 推出原题 `AgreesAtSeparation T`。移动格点极限通过紧集反证法给出局部界。若两个物理构形的某个坐标相同，仍只要求各点两两不同。
* [Bound](../output/StressTensor/Agreement/Bound.lean) 的 `agreement_of_bound hsm hsep hb` 只用最近格点的 `HasSeparatedLimit` 和 `ComponentBound`。后者控制每个磁阶在每个分离紧集上的九个矩阵基读数。两条路线均无须先证明分离核光滑。
* [Variable](../output/StressTensor/Agreement/Variable.lean) 的 `variable_limit` 在定标随 $1/a$ 变化时，直接从实际移动点极限推出任意分离测试的有符号积分极限。它允许两个定标乘子尚无极限。`single_limit` 只需移动一枚应力和任意多枚磁点。

## 重叠测试

[Construction](../output/StressTensor/Agreement/Construction.lean) 的 `construct h hK hb hd` 对给定磁场见证、同一核的最近格点极限、[壳预测二阶界](../output/StressTensor/Contact/Prediction.lean)和[单中心逐壳增量](../output/StressTensor/Agreement/Dyadic.lean)，得到同一个 `insertion K` 的 `HasSmearedLimit`、`AgreesAtSeparation` 和 `IsTracelessWithContacts`。

1. [Cell](../output/StressTensor/Agreement/Cell.lean) 把立方格各坐标四舍五入，半开单元允许半格并列。[Expansion](../output/StressTensor/Agreement/Expansion.lean) 用紧支测试的精确有限和及 [NonzeroQFT 的磁场展开](../../nonzero-qft/output/NonzeroQFT/Magnetization.lean)，把单元积分还原为 `smearedMoment`。联合单元体积为 $a^3(a^3)^m$，应力的 $a^{-3}$ 抵消第一项。空磁积也成立。
2. [Pointwise](../output/StressTensor/Agreement/Pointwise.lean) 用九个基矩阵和最近格点收敛处理依位置变化的极化。[Cut](../output/StressTensor/Agreement/Cut.lean) 在原格中心按上确界范数截断，保留半径等于阈值的点。有限个边界球面为零测集。[CutExpansion](../output/StressTensor/Agreement/CutExpansion.lean) 证明每条磁腿各自截断与整个联合积分截断严格相同。
3. [Outer](../output/StressTensor/Agreement/Outer.lean) 使用上述几乎处处收敛和一致平方积分上界。固定外半径时，磁窗可以彼此重叠。平方积分上界来自 [Contact.Exterior](../output/StressTensor/Contact/Exterior.lean) 的壳预测估计和磁性 Gram 界。
4. [Packet](../output/StressTensor/Agreement/Packet.lean) 的 `dyadic_of_centered` 将原点的 `CenteredBound` 传到所有实际中心，外盒取 $N=\lfloor 2R/a\rfloor+1$，整格边界的支撑完整保留。[Replace](../output/StressTensor/Agreement/Replace.lean) 逐标签替换乘积，保留积分内符号。[Far](../output/StressTensor/Agreement/Far.lean) 对向外加倍的次近壳做求和。
5. [Sum](../output/StressTensor/Agreement/Sum.lean) 的 `dyadic_removal` 将各中心 $C a^3(at)^\eta$ 的整半径折半误差求和至 $t=0$。若 $0<a\le\rho\le1/2$，总误差至多 $(2R+1)^3 C(2\rho)^\eta/(1-2^{-\eta})$。这里 $R$ 是固定测试外盒半径。
6. [Glue](../output/StressTensor/Agreement/Glue.lean) 直接以同一核的连续外积分在 $\rho\downarrow0$ 的极限定义单次插入。`limits` 同时证明这个极限和原格单次极限，允许所有磁窗与应力窗重叠。`insertion_exterior` 在应力窗与磁窗分离时给出完整积分公式，磁窗之间仍可重叠。连续外积分的误差有幂界。原格距收敛的速度未作断言。

## 核验

在本单元 `output/` 下执行 `./check StressTensor/Agreement/<name>.lean`。本支依赖已有的 Template、Sampling、Moving、Trace、Reflection.Translate 及 Contact 的 Test、Exterior、Band。

* 按 Cell、Expansion、Pointwise、Support、Cut、CutExpansion、Limit、Outer、Bound、Main、Variable、Removal、Glue、Replace、Far、Dyadic、Sum、Packet、Construction 的顺序单文件编过。[Verify](../output/StressTensor/Agreement/Verify.lean) 的 19 项入口均只依赖 `propext`、`Classical.choice`、`Quot.sound`。其中 Packet 需先检查 Contact.Band，Construction 需先检查 Contact.Exterior。
* `construct` 的两个格点估计前提必须分别证明。`dyadic_of_centered` 给出从原点的统一有限磁包估计到所有中心的转换，`construct` 本身未假定或证明 `HasWardIdentity`。此处未执行全工程构建或正式 Comparator。

[Contact.Main](../output/StressTensor/Contact/Main.lean) 的 `realize h hK hb` 已把逐壳增量归结到同一个格点壳预测界。该入口仍要求 `HasSeparatedLimit` 和 `PredictionBound`。

## 四色正期望

[Color.Main](../output/StressTensor/Color/Main.lean) 的 `StressTensor.Color.exists_positive hμ` 只要求 `IsSubsequentialScalingLimit ν p a μ`。它给出四个光滑、非负、紧支、两两不交且支在双镜正象限中的测试，将四者分别投影到四个颜色，所得乘积的真空均值严格为正。

1. 复用 [Ising I 的有序测试](../../ising-i-lean/output/IsingI/OrderedTests.lean)。[Transport](../output/StressTensor/Color/Transport.lean) 把固定构形沿 $(1,1,0)$ 平移至双镜远处。每个镜像内部的矩由刚体不变性保持。不同镜像的相对位移逃离每个紧集，混合二点趋零。
2. [Cluster](../output/StressTensor/Color/Cluster.lean) 用切换不等式，只需每个跨镜像四色项中一条长配对腿，便知该项的负四阶累积量趋零。[Weight](../output/StressTensor/Color/Weight.lean) 在每个 Wick 配对中同时置换首色及其配对色的镜像标签，反转系数而保持极限，故三组配对总和均为零。
3. 四腿同镜像的每项投影系数为 $-1/256$。[Expansion](../output/StressTensor/Color/Expansion.lean) 的 `word_limit` 给出平移后四色期望的极限为原构形负四阶累积量的 $1/64$。Ising I 的严格负四阶累积量保证该值为正。

[Interior](../output/StressTensor/Color/Interior.lean) 的 `exists_positive_inside` 另用尺度协变，将同一个四色正期望放进任意给定的正半径球。

## 内外探针

* [Dilation](../output/StressTensor/Color/Dilation.lean) 给出带磁场维数的径向缩放以及正象限和支撑的变换。有限族正象限紧支探针的闭支撑在原点留有正间距。[Append](../output/StressTensor/Color/Append.lean) 与 [Extension](../output/StressTensor/Color/Extension.lean) 保持原探针不动，在其内侧加入缩向原点的真空探针。
* [Switch](../output/StressTensor/Color/Switch.lean) 使用 [径向聚类](../output/StressTensor/ParityBridge/Cluster.lean) 把新增四色探针的真空期望乘进极限，保留非零检测。[Align](../output/StressTensor/Color/Align.lean) 的 `aligned` 接到 [Detect](../output/StressTensor/Detect/Main.lean) 与 [ParityBridge](../output/StressTensor/ParityBridge/Selection.lean)，使外词检测 $x$、内词检测 $y$，两词的每色次数同奇偶。
* [Orbit](../output/StressTensor/Color/Orbit.lean) 从正象限与互离支持推出所有轨道像互离。[Local](../output/StressTensor/Color/Local.lean) 的 `Window.limit_annulus` 用同一正半径控制四个反射像，再取几乎处处收敛子列。由此 `smoothSum` 的依概率极限对内外两个局部场均几乎处处强可测。

## 球面矩核积分

[Probe](../output/StressTensor/Color/Probe.lean) 的 `reads_unit hμ hcf h hl hv` 给出球面归一磁点的单槽积分公式。这里 $h$ 是原题磁见证，$h_\mu$、$h_{cf}$、$h_l$ 分别给同一方差单位下的磁场子列极限、共形性和全尺度极限，$h_v$ 是 [Joint.MagneticFamily](../output/StressTensor/Joint/Spin.lean)。

1. [Recovery](../output/StressTensor/Color/Recovery.lean) 从格点预测逼近误差得到固定外记录下中心与半径的联合极限。[Dominated](../output/StressTensor/Color/Dominated.lean) 在紧支上提取共同上界，与 [Mollifier.magnetic](../output/StressTensor/Mollifier/Magnetic.lean) 的卷积极限比较。再用 [球面与立方体的预测配对](../output/StressTensor/Shear/Matrix/Spin.lean)，立方体半径取球半径的四分之一。
2. [Gap](../output/StressTensor/Color/Gap.lean) 对有限个互离紧支取统一正半径。[Reading](../output/StressTensor/Color/Reading.lean) 把还未替换的所有磁场读数和已替换的有界读数合成一个局部平方可积读数。[Fubini](../output/StressTensor/Color/Fubini.lean) 用固定壳上点读数的连续性及一致本质界证明绝对可积。[Iteration](../output/StressTensor/Color/Iteration.lean) 据此逐槽交换，空磁积也成立。
3. [Integral](../output/StressTensor/Color/Integral.lean) 的 `separated_integral` 对内外半径 $0<r\le R$ 间的任意有号互离紧支磁窗，给出完整构形空间上的积分及可积性。取 $r=\exp(-t)$、$R=1$ 后，`sandwich_integral` 的系数是 $\exp(-3t)$。[Volume](../output/StressTensor/Color/Volume.lean) 对每一坐标独立反射并将积分限于共同外盒。
4. [Representation](../output/StressTensor/Color/Representation.lean) 和 [Vanishing](../output/StressTensor/Color/Vanishing.lean) 将每色偶数的分离傅里叶消去传到有号磁窗积分。[Exclusion](../output/StressTensor/Color/Exclusion.lean) 利用 [充分长环域上的非零检测](../output/StressTensor/ParityBridge/Existence.lean) 排除两个非零最低态同时满足这些消去式。[Realization](../output/StressTensor/Color/Realization.lean) 把同一个球面矩核接至任意径向时刻。最后 [Probe](../output/StressTensor/Color/Probe.lean) 的 `zero_of_unit` 从规范单位磁态矩核的 `Separation.separated` 推出 $x=0$ 或 $y=0$。

全支已通过 27 个文件的共享增量检查，[Color.Verify](../output/StressTensor/Color/Verify.lean) 中 29 项入口均只依赖 `propext`、`Classical.choice`、`Quot.sound`。这里的 `separated` 是对矩核配对消去的实质前提。从同轨道配对消去得到这一前提由分离分支处理。球面表达也未替代原题中的实际格点应力收敛。
