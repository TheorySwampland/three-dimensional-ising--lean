# 单次插入与重叠磁窗

[入口](../output/StressTensor/Contact/Main.lean)在命名空间 `StressTensor.Contact`。对[强版题面](../input/README.md)的任意指定磁见证 `h : IsMagneticCFTLimit ν z μ R Δ`，所有格距极限都走 `𝓝[>] (0 : ℝ)`。

* `realize h hK hb` 给同一个 `Agreement.insertion K` 的 `HasSmearedLimit`、`AgreesAtSeparation` 与 `IsTracelessWithContacts`。应力与各磁窗可任意重叠。前提 `hK : HasSeparatedLimit ν z ℓ K` 及 `hb : PredictionBound ν ℓ` 仍须由原始见证推出，不能将二者作为题面新前提。后者可由 [Unit.Calibrated.prediction](../output/StressTensor/Unit/Main.lean) 提供。
* `removal h hb` 给逐中心格点截断的总误差随半径趋零的统一估计，无需先给出分离极限。`exterior_error h hK hb hH hf` 将该估计转成连续极限上半径 $0<ρ≤1/2$ 的 $Bρ^η$ 误差，$η>0$。此处没有断言单次插入按格距的收敛速度。

## 证明

1. [Charge](../output/StressTensor/Contact/Charge.lean) 以原格有符号主项的远自旋测量定义磁荷，并证明立方群不变性。[Cubic](../output/StressTensor/Contact/Cubic.lean) 与 [Template](../output/StressTensor/Contact/Template.lean) 核对每个模板分量的零磁荷，允许乘任意立方对称标量窗。[Near](../output/StressTensor/Contact/Near.lean) 将此消去传给实际壳预测与径向单磁腿之积，用 [Principal](../../unique-cft-lean/output/UniqueCFT/Lattice/Report/Response/Principal.lean) 留下 $(r/R)^ζ$ 的增益。
2. [Prediction](../output/StressTensor/Contact/Prediction.lean) 在 $s≤1$ 直接使用模板，否则用半径 $s$ 处实际自旋记录的条件期望。只需此预测的二阶矩有 $O(s^{-6})$ 界。[Gram](../output/StressTensor/Contact/Gram.lean)、[SpinGram](../output/StressTensor/Contact/SpinGram.lean)、[Window](../output/StressTensor/Contact/Window.lean)、[Row](../output/StressTensor/Contact/Row.lean)、[Test](../output/StressTensor/Contact/Test.lean) 与 [Exterior](../output/StressTensor/Contact/Exterior.lean) 将这条界和磁 Wick 估计用于外部格点核的平方可积性，允许磁点互撞。
3. [Moment](../output/StressTensor/Contact/Moment.lean) 与 [Field](../output/StressTensor/Contact/Field.lean) 给有符号磁窗和任意子乘积的高阶矩估计。[Band](../output/StressTensor/Contact/Band.lean)、[Scale](../output/StressTensor/Contact/Scale.lean)、[Control](../output/StressTensor/Contact/Control.lean) 与 [Sample](../output/StressTensor/Contact/Sample.lean) 在选择中心和格距前固定全部常数，包含局部替换一个磁窗为常数的余项。
4. [Cost](../output/StressTensor/Contact/Cost.lean) 与 [Pair](../output/StressTensor/Contact/Pair.lean) 分别处理最近腿的变化量、两条腿同近、第二条腿较远。最后一种情况对次近半径 $l$ 多得 $al$，可按倍增半径求和。[Sum](../output/StressTensor/Contact/Sum.lean) 先逐个替换其余标签，再从外向内合计。[Dyadic](../output/StressTensor/Contact/Dyadic.lean) 逐个替换最近腿，得到统一的 $Ca^3(at)^η$ 折半误差。最后用 [Agreement](agreement.md) 逐中心汇总和去截断。

## 检查

上述 22 个 Lean 模块逐文件通过 `output/./check StressTensor/Contact/<name>.lean`。[Audit](../output/StressTensor/Contact/Audit.lean) 对 `realize` 与 `exterior_error` 只报告 `propext`、`Classical.choice`、`Quot.sound`。未运行全仓构建、正式 Comparator 或核重放。

## 仿射单元

[Principal](../output/StressTensor/Contact/Principal.lean) 已通过。用 `Origin.exists_origin ν` 固定有符号主项常数和指数，在选择窗、尺度和噪声截断前完成。`Origin.cancellation` 对自旋全翻转奇、且在某一立方变换下奇的任意局域读数同时消去均值与磁荷。`Origin.pair` 直接给残余配对界。无噪声仿射单元的比较见下节。

## 仿射单元的接续

[Neutral](../output/StressTensor/Contact/Neutral.lean) 的 `paired_bound_weak` 允许近腿读数先与局域增量一同平均噪声，只用一阶绝对矩和与四阶矩有界测试的配对界。均值和磁荷消失后，最近外腿的每次倍增仍多得一份线性半径增益。

* [Projection](../output/StressTensor/Contact/Projection.lean) 使用原格壳 $t/4$ 的条件期望，保留仿射读数的立方群特征。[Stop](../output/StressTensor/Contact/Stop.lean) 在支撑半径的两倍处停止折半，一次性付完内层误差。[Regime](../output/StressTensor/Contact/Regime.lean) 的 `exists_regime` 同时选择仿射比较和重叠估计的指数，满足 $0<θ<η$、$θ≤δ$、$ω(3+θ)≤θ$，其中 $η=\min(ζ,1/4)$。[Uniform](../output/StressTensor/Contact/Uniform.lean) 与 [CoarseUniform](../output/StressTensor/Contact/CoarseUniform.lean) 分别控制两种极限中的 $t^3(at)^θ$ 加权预测。
* [Passage](../output/StressTensor/Contact/Passage.lean) 的 `AffineAgreement.tensor` 对每个对称无迹紧支场给原格矩与无噪声仿射整窗读数之差趋零，宽度取幂次。[Profile](../output/StressTensor/Contact/Profile.lean) 的 `ProfileData.realize_signed` 由联合强收敛、同一核的表示、完整磁极限、双通道真实增量二阶界、镜像适配和读数见证给出非零定标、仿射比较和单次插入三项。此步尚未决定定标符号。
* [Coarse](../output/StressTensor/Contact/Coarse.lean) 固定 $h>0$，取最接近 $h/a$ 的奇宽 $s$，遇并列取大者，裁剪倍数为 $M=h^{-ω}$。[CoarseSlot](../output/StressTensor/Contact/CoarseSlot.lean) 用同一个中间物理半径比较完整仿射磁窗、裁去 $4Mh$ 的磁窗与单环模板。先固定精度，再选中间半径，再固定充分小的 $h$，最后取充分小的格距 $a$。[CoarseCenter](../output/StressTensor/Contact/CoarseCenter.lean) 按五个极化和任意平移磁窗重构原格中心和。[CoarseAgreement](../output/StressTensor/Contact/CoarseAgreement.lean) 的 `tensor` 与 `cut` 分别给两种裁剪的误差控制。
* [Bridge](../output/StressTensor/Contact/Bridge.lean) 的 `ProfileData.two_scale` 将已固定的带号定标、双镜扇区的线性系数和裁剪余项接入上述估计。给定 [Construction.Calibration](../output/StressTensor/Construction/Calibration.lean) 的 `B`，表达式 `(B.profile.two_scale h B.signed B.margin B.scalar htail).ward` 提供 `Ward.Calibration ν z B.ℓ B.ω`，额外前提是 `htail : ∀ j : Unit.Channel, Affine.Locality.Tail ν j.polarization`。这一步未处理真实噪声、平移、旋转和尺度的其余 Ward 项。


## 单近噪声腿

令 $s$ 为最接近 $h/a$ 的奇数格宽，$M=h^{-ω}$，$t=\lfloor sM\rfloor+1$。先取 $a\downarrow0$，再取 $h\downarrow0$。满足 $3ω<η(1-ω)$ 的指数可由 `Margin.noise` 直接取得。

* [Noise](../output/StressTensor/Contact/Noise.lean) 的 `noise_sum` 处理任意有限磁覆盖域、局域读数和磁标签。若读数在 $t$ 内、均值和磁荷均消失，且二阶范数不超过 $B(at)^3z(a)\operatorname{arm}(t)$，则 $s^{-3}$ 乘所有中心和标签的配对绝对值之和趋零。[NoisePair](../output/StressTensor/Contact/NoisePair.lean) 的 `magnetic_control` 仅选磁矩常数，共用结构中不用的张量取恒零，未将此辅助读数用作应力定标。
* [Detector](../output/StressTensor/Contact/Detector.lean) 和 [NoiseLevel](../output/StressTensor/Contact/NoiseLevel.lean) 将真实探测腿分成中心值和一阶余项。[LegPair](../output/StressTensor/Contact/LegPair.lean) 由 [Mirror.Noise.Main](../output/StressTensor/Mirror/Noise/Main.lean) 对无迹极化给出的消去、[Mirror.Noise.Level](../output/StressTensor/Mirror/Noise/Level.lean) 的二阶矩和磁窗乘积界估计两部分。[NoiseLeg](../output/StressTensor/Contact/NoiseLeg.lean) 的 `noise_leg_sum` 只保留实际局部 `Affine.noisy` 增量的统一二阶矩前提。最终误差由 $h^{η(1-ω)-3ω}$ 控制。
* [Expense](../output/StressTensor/Contact/Expense.lean) 的 `double_expense` 与 `tail_expense` 分别处理两近腿和裁剪尾项，要求 $ω<1/3$ 与 $3<ωN$。

累计 57 个模块通过共享单文件检查。更新后的 [Audit](../output/StressTensor/Contact/Audit.lean) 对 15 项入口均只报告 `propext`、`Classical.choice` 和 `Quot.sound`。

## 总装

[Construction.Displacement](../output/StressTensor/Construction/Displacement.lean) 以 [Affine.fixed_tail](../output/StressTensor/Affine/Actual.lean) 提供双通道裁剪尾项。任意无迹场的零截断到外截断转换可用 [CoarseAgreement.shear](../output/StressTensor/Contact/Shear.lean)。真实噪声项在统一常数 $B$ 下将 [Affine.noisy_mass](../output/StressTensor/Affine/Actual.lean) 同时应用于单近和双近两项，前者使用 `noise_leg_sum`，后者使用 `double_expense`。
