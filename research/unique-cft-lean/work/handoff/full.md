# full 接力

2026-12-15。验收范围以[总核验状态](../STATE.md)和 Comparator 为准。此页仅给出本分支的可复用定理及其前件。

## 单位与全极限

[Limit/Equivalence](../../output/UniqueCFT/Limit/Equivalence.lean) 在固定临界态下以 Ising I 的紧性证明 `UniqueVarianceLimit.exists_full` 和 `unique_variance_limit_iff_unique_full_limit`。任一方差探针只要所有子列极限相同，就对所有正实格距有同一个全极限。换探针与任意正单位下的非零弱极限见 [TestChange](../../output/UniqueCFT/Limit/TestChange.lean) 及 [Full](../../output/UniqueCFT/Limit/Full.lean)。该归约未证明子列唯一。

## 伸缩与共形

[ObservationBoundPath](../../output/UniqueCFT/Conformal/ObservationBoundPath.lean) 的 `conformal_of_scale_limit (ν := ν) hμ hs hK` 从实际子列极限、伸缩协变及分离矩表示推出同一核的共形协变。筛蔽、多层观测、路径与格点证明见[观测分支](../OBSERVATION.md)。[ContinuationTime](../../output/UniqueCFT/Conformal/ContinuationTime.lean) 另提供各高阶偶数阶在一个互异点开片上的时间 Ward 恒等式向全域的解析延拓。连续核与格点比较分别用 [Analytic](../../output/UniqueCFT/Field/Analytic.lean)、[TwoPoint/Reflection](../../output/UniqueCFT/Lattice/TwoPoint/Reflection.lean)、[Even/Moment](../../output/UniqueCFT/Lattice/Even/Moment.lean)。

## 平面更新

[Definition](../../output/UniqueCFT/Entropy/Planar/Basis/Definition.lean) 记更新投影为 Q，局域代数为 S。假定 Q 在 S 中中心支撑为一、压缩代数 Q S Q 交换，且有任意多个两两不交的条件正事件。[Units](../../output/UniqueCFT/Entropy/Planar/Basis/Units.lean) 的 `exists_countableUnits` 给出可数矩阵单位，首个对角元恰为 Q。

* [Rank](../../output/UniqueCFT/Entropy/Planar/Basis/Rank.lean) 在压缩代数内用 Bessel 不等式排除有限列族已占满任一非零条件分量的可能性。
* [Completion](../../output/UniqueCFT/Entropy/Planar/Basis/Completion.lean) 通过极分解和有限组条件正事件补齐一个缺失方向。[Sequence](../../output/UniqueCFT/Entropy/Planar/Basis/Sequence.lean) 每步包含指定的下一列。[Total](../../output/UniqueCFT/Entropy/Planar/Basis/Total.lean) 由可分性与满中心支撑得到对角和强收敛到一。
* [Stage](../../output/UniqueCFT/Entropy/Planar/Basis/Stage.lean) 把矩阵单位用于已修正的实际更新投影。`Correction.units` 只需局部参考密度恒等式、联合生成与正条件质量。没有假设条件概率一致远离零。[Matrix](../../output/UniqueCFT/Entropy/Planar/Basis/Matrix.lean) 将局部矩阵逼近沿内部紧覆盖推广到每个有界开域，包括空集。

## 磁窗联合

[Event](../../output/UniqueCFT/Lattice/GermJoin/Event.lean) 的 `Coupling.LocallyGenerated μ` 表明在边界可由有限长曲线覆盖的平面区域内，任意一条这样的缝以外的局部小球记录足以生成原记录。联合等式在原场律下按零测集取商。允许无界区域。

1. [LocalUnion](../../output/UniqueCFT/Field/Coupling/LocalUnion.lean) 通过拆分紧支光滑测试，精确识别不交开体域的联合。正距二片的局部场经有界赔率与递减交交换，再由 [Separated](../../output/UniqueCFT/Lattice/GermJoin/Separated.lean) 合成有限片。
2. [Tile](../../output/UniqueCFT/Lattice/GermJoin/Tile.lean) 和 [Cover](../../output/UniqueCFT/Lattice/GermJoin/Cover.lean) 先固定正方格网，再把每格统一向内退缩。所有退缩的边带可由同一条曲线的细管控制。
3. [Generated](../../output/UniqueCFT/Lattice/GermJoin/Generated.lean) 两次使用 [Retreat](../../output/UniqueCFT/Lattice/GermJoin/Retreat.lean) 的原格窄带估计。第一次在固定方格网上消去格缝。第二次用整块方格逼近远离边界与指定曲线的紧集。[Unbounded](../../output/UniqueCFT/Lattice/GermJoin/Unbounded.lean) 沿圆盘截断穷尽无界区。
4. [Window](../../output/UniqueCFT/Lattice/GermJoin/Window.lean) 的 `Records.split_of_generation` 覆盖全平面与嵌套窗外部两类分解，`Records.generate_of_fine` 提供圆缝小窗生成。[Regular](../../output/UniqueCFT/Lattice/Planar/Regular.lean) 从联合生成和实际参考密度得到局域性与刚体协变。反向外部交集由 law 负责。
5. [Split](../../output/UniqueCFT/Lattice/GermJoin/Split.lean) 从任意实际子列极限推出 `Coupling.locallyGenerated hμ`、`Records.split` 与 `Records.seam_generate`。依赖 [GermUnion](../../output/UniqueCFT/Entropy/Kosaki/GermUnion.lean) 的递减联合定理与 [Neighborhood](../../output/UniqueCFT/Lattice/Reserve/Neighborhood.lean) 的实际有限赔率。

## 有符号读数

[Prediction](../../output/UniqueCFT/Lattice/Signed/Prediction.lean) 与 [Centered](../../output/UniqueCFT/Lattice/Signed/Centered.lean) 通过 `Transfer.separates_shell` 在无限临界态上把任意实读数投到中间立方壳。所得协方差保持，单个读数的一阶绝对矩不增。投影减去均值后由普通相对混合估计得到对每个壳图样一致的界。

[Factor](../../output/UniqueCFT/Lattice/Signed/Factor.lean) 的 `spinCov_shell` 以分离壳全部有限图样的加权和精确分解协方差。[Composition](../../output/UniqueCFT/Lattice/Signed/Composition.lean) 对有限和做对称化，[Submultiplicative](../../output/UniqueCFT/Lattice/Signed/Submultiplicative.lean) 据此证明 `SignedDeterminantAt.compose`，保留二阶余子式带来的二分之一因子。[Power](../../output/UniqueCFT/Lattice/Signed/Power.lean) 的 `signedDeterminant_of_unit` 在某固定倍率 b 下只需归一化系数不超过一，[MinorDecay](../../output/UniqueCFT/Analysis/MinorDecay.lean) 就能给出幂增益，指数取 log 2 / log b。

[ScaleChoice](../../output/UniqueCFT/Lattice/Signed/ScaleChoice.lean) 从两个发散尺度的序列条件选出对所有正初半径同时有效的一组倍率。[Amplify](../../output/UniqueCFT/Lattice/Signed/Amplify.lean) 的 `BoundedShell.power` 用两侧预测与平移恢复一般读数的行列式幂增益。该引理需要 [BoundedShell](../../output/UniqueCFT/Lattice/Signed/Bounded.lean) 的双壳小量估计。整个分支的无条件结论为 [Proof](../../output/UniqueCFT/Lattice/Signed/Proof.lean) 的 `Mixing.signedDeterminant ν`。[Table](../../output/UniqueCFT/Lattice/Signed/Table.lean) 另给任意有限 Markov 表的中心化行列式界。

[Average](../../output/UniqueCFT/Analysis/Fusion/Average.lean) 的 `paired_upper`、`paired_variance` 估计两个独立等概率下标中较大下标处的读数。证明适用于任意单调线性泛函和有符号读数。[Array](../../output/UniqueCFT/Analysis/Fusion/Array.lean) 给有限平均与 `map_paired`。

## 仿射参考系

[FlatCoordinate](../../output/UniqueCFT/Geometry/Pulse/FlatCoordinate.lean) 与 [FlatFrame](../../output/UniqueCFT/Geometry/Pulse/FlatFrame.lean) 对斜率严格小于一的仿射图给出 `a.frame ha`、`a.frame_graph ha`、`a.frame_spacelike ha`、`a.covariant ha S`。沿一个方向做 Lorentz 推进、零旋转和平移即可使用原有 `Geometry.Wedge.System` 的三条协变关系。[FlatIntersection](../../output/UniqueCFT/Lattice/Planar/FlatIntersection.lean) 的 `FlatSeam.exists_intersection S ha hne hk` 保证与另一相异仿射平面在任意紧集内的交缝有界且可由有限长曲线覆盖。平行不交时也适用。

## 移动圆盘

[ArmDrift](../../output/UniqueCFT/Geometry/Pulse/ArmDrift.lean) 的 `arm_drift` 用两端点的最优二次上界与下界控制原函数的梯形误差，只要求 `c' = 2b` 和 `b` 的 Lipschitz 界。[ArmQuadratic](../../output/UniqueCFT/Geometry/Pulse/ArmQuadratic.lean) 的 `arm_quadratic` 用圆弦恒等式给出类空间隔的统一正下界。[ArmMinkowski](../../output/UniqueCFT/Geometry/Pulse/ArmMinkowski.lean) 的 `arm_minkowski` 再把时间差平方控制到该间隔。

## 局域磁场导数

[PlaneEstimate](../../output/UniqueCFT/Conformal/Magnetic/PlaneEstimate.lean) 的 `Magnetic.window_estimate P hμ hK hR D hp hf hc hs hev hd hH` 对应磁场稿的式 (1) 至式 (2)。`exists_time_window` 给出实偶光滑紧支概率窗。输出适用于 [HeatLeading](../../output/UniqueCFT/Conformal/Magnetic/HeatLeading.lean) 的任意正指数的局域有界近似、时间反射实性及未来锥强导数。同文件的 `window_real_estimate` 直接返回局域有界、自伴、中心化且真空像实的算子。

1. [TraceSource](../../output/UniqueCFT/Conformal/Magnetic/TraceSource.lean) 在每个固定空间尺度用局域实乘子逼近零时磁窗。[TimeCutoff](../../output/UniqueCFT/Conformal/Magnetic/TimeCutoff.lean) 证明共轭的强时间平均保持自伴性和真空逼近的任意幂误差。[PlaneCutoff](../../output/UniqueCFT/Conformal/Magnetic/PlaneCutoff.lean) 将此用于实际对数截断及两枚半径为 `40h` 的完成网菱形。
2. [Taylor](../../output/UniqueCFT/Analysis/Stencil/Taylor.lean) 与 [Scale](../../output/UniqueCFT/Analysis/Stencil/Scale.lean) 按给定正指数固定差分阶数。由 [HigherDiamond](../../output/UniqueCFT/Conformal/Domain/HigherDiamond.lean) 的任意阶图范数界，[Approximation](../../output/UniqueCFT/Conformal/Magnetic/Approximation.lean) 使两份差分的差强逼近两个斜生成元的差。对真空的均值严格为零。
3. [PlaneVelocity](../../output/UniqueCFT/Conformal/Magnetic/PlaneVelocity.lean) 的 `timeVector_velocity` 借 [CompletedLocal](../../output/UniqueCFT/Conformal/Diamond/CompletedLocal.lean) 在半径 `5h` 的实局域子空间上识别未来锥生成元。[LocalReflection](../../output/UniqueCFT/Conformal/Magnetic/LocalReflection.lean) 证明反酉交换标准代数时模时间反转。[PlaneReality](../../output/UniqueCFT/Conformal/Magnetic/PlaneReality.lean) 则在实际时间反射下验证导数为实。

本分支使用完成网上的平面局域性 `hp` 和未来锥对偶循环性 `hd`。角向输入 `hH : WindowHeights hμ hR` 仅要求对充分小的正 `h` 存在 `10h ≤ L < 80h` 使半径 `5h` 的探针满足 `Future.CompletedHeights`。可由 `windowHeights_of_all` 取 `L = 10h`。合流后的 [Model/Magnetic](../../output/UniqueCFT/Model/Magnetic.lean) 的 `fixed_of_probe_comparison` 从角向高度比较推出固定性。该比较仍是这一归约的前件。

## 两圆盘换标架

[Frame](../../output/UniqueCFT/Geometry/Sector/Frame.lean) 的 `FrameChange m F G` 只要求两轮廓连续且非零 `r` 处满足 `G r = r^2 * F (m - 1/r)`。把零旋转与空间半周转动复合，得到固定锥顶的 Lorentz 变换。两侧缺失的方向由连续性补回。[FrameTail](../../output/UniqueCFT/Geometry/Sector/FrameTail.lean) 只用一端的抛物线下界和开性消去高度截断。

[Invert](../../output/UniqueCFT/Geometry/Sector/Transfer/Invert.lean) 的 `Panel.swap` 同时处理两个朝向。它构造两只新圆盘、给出四角及其截断前后区域的精确等式。[Conformal/Sector/Frame](../../output/UniqueCFT/Conformal/Sector/Frame.lean) 的 `Modular.Sector.frame_four` 通过 Wightman 空间上真实刚体作用和完成网协变，把新坐标中的模群四角关系传回原坐标。

## 核验

在 `output/` 中用 `./check UniqueCFT/Lattice/GermJoin/Window.lean -DwarningAsError=true` 等作严格增量检查，用 `./layer` 检查分层。独立检查入口为 [FullPathAudit](../../draft/FullPathAudit.lean)、[FullUnitsAudit](../../draft/FullUnitsAudit.lean)、[FullPlanarAudit](../../draft/FullPlanarAudit.lean)、[FullGermAudit](../../draft/FullGermAudit.lean)、[FullSignedAudit](../../draft/FullSignedAudit.lean)、[FullFrameAudit](../../draft/FullFrameAudit.lean)、[FullMagneticAudit](../../draft/FullMagneticAudit.lean) 和 [FullSectorAudit](../../draft/FullSectorAudit.lean)。各入口列出的定理依赖仅含 `propext`、`Classical.choice`、`Quot.sound`。完整构建和题面验收由主会话执行。

## 交接快照

2026-12-15 12:02 UTC。收到紧急交接通知，已停止新工作。上文已完成项留在共享工作树，没有自行提交或改公共入口。最新两组为磁窗与两圆盘反演。两套审计分别覆盖 11、10 条声明，均只有三条标准公理。最后一次 `./layer` 在 4578 文件时通过，早于下述四份新增文件。未跑全量 Lake 或 Comparator。没有自有后台任务。

## 待续的共同圆弧

新任务来自 euclidean，数学入口为研究缓存的 `20261214-absolute-magnetization/work/crown.md` 式 (1)。目标在 `UniqueCFT.Selection.FiniteArm` 下以实际临界态、`0 < α`、`α ≤ 1/8` 证明 `∃ (A K ρ : ℝ) (n₀ : ℕ), 0 ≤ A ∧ 0 ≤ K ∧ 0 < ρ ∧ ρ ≤ Real.pi/2 ∧ SeamBudget ν PolygonLabel.uniform α A K ρ n₀`。已有 [Derivative](../../output/UniqueCFT/Lattice/Inner/Polygon/Derivative.lean) 定义和 [Labels](../../output/UniqueCFT/Lattice/Inner/Polygon/Labels.lean) 均匀标签。只处理该共同弧。多边形径向比较 (3)(4) 至 (5) 由 euclidean 负责。

最新未合并文件 [Layout](../../output/UniqueCFT/Geometry/Crown/Layout.lean)、[Coordinate](../../output/UniqueCFT/Geometry/Crown/Coordinate.lean)、[Separation](../../output/UniqueCFT/Geometry/Crown/Separation.lean) 及 [Partition](../../output/UniqueCFT/Geometry/Crown/Partition.lean) 共四份均经单文件 `./check … -DwarningAsError=true` 严格通过，最后一次 Partition 返回码 0。此四份尚未接入实际 CMI 或主证明，也未经独立公理审计。以下是待验设计。

* 固定两切点 (±X,0)，令 a=π/(2n)，s=sin a，c=cos a，d=N/(1000n)，δ 取 d²/(1000N) 一类的小数。局域坐标 along 是切线向外，above 是外法向。直接在两个切点下方放半径 d 的内切盘。初始圆头条 B 须包含两盘及 patch。U 取两端中间随 r 扫过的上部，V 是全部其余多边形区域扣除 B 与 U。用 `Layout.Split U B V` 打包。共同包络 envelope 要求 above < 0，且 |along|≥d 时 above≤−4δ，可用圆弧切线角 a±d/(4N) 的支撑不等式。尚未证 Split 的实际实例、固定 X 首入链 (3)、标签换元和时间卷积。
* 下一声明建议在 `Geometry/Crown/Band.lean` 给 `Layout.band_separated (g : Layout) (i j : Bool) : g.Separated (g.band i j) (g.guard i ∪ g.wing i)ᶜ`，直接用 guard 的定义。再给 `guard_separated` 控 `g.guard i` 与 `g.wing (!i) ∪ g.joint`、`far_separated` 控 `g.wing i ∖ g.keep i` 与 `(g.keep i ∖ (g.band i true ∪ g.band i false)) ∪ g.wing (!i) ∪ g.joint`，以及 `g.Separated (g.group true) (g.group false)`。复用 Partition 的 inner_location、outer_location、keep_location。切带横距在 5d/4 至 3d/2 间，盘横距小于 9d/8，护片 δ≤d/100。近端及护片的法向在 (−2d,0)，均可放进本侧盘的两条水平臂旋转像。左端取反切向以用刚体平均，交换两臂不改变条件量。
* 抽象拼接复用 `Entropy.Inner.Rectangle.{Opening,Clip,Pin.Result,Finite}`。先在条件 B 深处除去 opening，由纯性付一次普通互信息。Split.inlet、outlet、bridge、remaining 正好接 move_condition。对双盘和两翼套 Law.conditional_cut，再用 conditional_split_sharp 后分别接 tube_gap 和 contact_le_excess。尚需在 `Lattice/Inner/Crown` 给共同钉扎下任意正距两组的普通互信息界。可用 PlaneShell.Geometry 的 level 取平面到第一组的距离，半径 2R，厚度 δ/16，三维覆盖给 O((1+R/δ)^3)。向主会话申请了协同，停止时尚未收到分工确认。
* 以上未闭合项均不作为已证前提。后续从 `output/` 增量复验，按实际核验结果汇报。
