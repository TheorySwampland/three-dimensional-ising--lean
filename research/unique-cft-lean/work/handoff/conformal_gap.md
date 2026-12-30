# conformal_gap 交接

2026-12-15 10:02 UTC。单片有限积分已增量核验，实际阵列的组装由 full、profiles、classification 等接入。全域共形协变与无条件唯一性仍以[主核验状态](../STATE.md)为准。

## 单片入口

[数学推导](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261215-unique-cft/work/conformal-probe.md)记录两格独立细化、近对球心积分、固定窄窗上的探针极限和随格距改变的磁权。一般背景见[有限维报告](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261215-unique-cft/work/conformal-observation.md)和[观测路线](../OBSERVATION.md)。以下相对 [Probe](../../output/UniqueCFT/Conformal/Probe/)。

* [Model](../../output/UniqueCFT/Conformal/Probe/Model.lean) 的 `LocalExperiment.kernel_of_grid_limit` 给任意微观族的 `KernelEstimates`。参数取自 [LocalParameter](../../output/UniqueCFT/Lattice/Collision/LocalParameter.lean)，Jacobian 代价为八，速度取 `W * H`。局部报告、静默及后验等式仅需沿微观指标最终成立。
* [Input](../../output/UniqueCFT/Conformal/Probe/Input.lean) 的 `LocalExperiment.input_of_local_reports` 给真实输入的正矩上盖二。输入可有独立图与格距，取其自身 exterior 的两份相同阵列、自配对和自身像域。
* [GridTail](../../output/UniqueCFT/Conformal/Probe/GridTail.lean) 的 `GridLimit.estimates` 将真实条件核的离散导数、薄层误差和局部模连续合到 Jacobian 换元。它只用 [LocalReports](../../output/UniqueCFT/Conformal/Probe/LocalReports.lean) 的局部 `SiteDose` 和 [Quiet](../../output/UniqueCFT/Conformal/Probe/Quiet.lean) 的正距离内域无场条件。远端剂量不必一致有界。早期全域版 `Reports`、`GridFamily` 只适用于所有方向都有同一剂量上盖的特殊情形。
* [Interpolation/Assembly](../../output/UniqueCFT/Conformal/Probe/Interpolation/Assembly.lean) 建立抽象 `Patch.estimates`。[Subwindow](../../output/UniqueCFT/Conformal/Probe/Subwindow.lean) 由任意域的局部重叠矩同时控制碰撞圆管和七类导数盒。[Even](../../output/UniqueCFT/Conformal/Probe/Even.lean) 的 `Parameter.budget` 汇合三个格向。
* [Uniform](../../output/UniqueCFT/Conformal/Probe/Uniform.lean) 的 `KernelEstimates.coefficient` 允许两个磁权随格距变化。[Local](../../output/UniqueCFT/Conformal/Probe/Local.lean) 的 `log_change_of_kernels` 接到 gaussian 的 [LocalWindow](../../output/UniqueCFT/Conformal/Probe/LocalWindow.lean) 动态版本，再接 [WindowStep](../../output/UniqueCFT/Conformal/Deformation/WindowStep.lean)。必须把精确归一化系数 `cellScale` 留在磁权内，格点场保留原始 `Lattice.Collision.field`。

在 [output](../../output/) 依次运行 `./check UniqueCFT/Conformal/Probe/Model.lean -DwarningAsError=true` 与 `./check UniqueCFT/Conformal/Probe/Input.lean -DwarningAsError=true` 可复核这两个端点。各单元已按依赖顺序增量检查，无待修错误，未提交。整个工程的统一构建和 Comparator 核验由主会话负责。

## 平面局域网

2026-12-15 10:54 UTC。以下入口均已通过严格增量检查。

* [Canonical](../../output/UniqueCFT/Lattice/Planar/Canonical.lean) 的 `UniqueCFT.Entropy.Planar.physical_net (ν := ν) hμ` 只需 `hμ : IsSubsequentialScalingLimit ν p a μ`。在 `Space globalGerm μ.toMeasure` 上得到同一组 von Neumann 代数，对任意 [Records](../../output/UniqueCFT/Lattice/Planar/Records.lean) 的实现相等，满足 `PlanarLocal`、`PlanarRigid` 与所有半径的 `CircleCover`。真实耦合用 [PlaneReferencePatch](../../output/UniqueCFT/Lattice/PlaneReferencePatch.lean) 的 `Records.ofRealization`，无指定耦合时用 `canonical`。
* [Physical](../../output/UniqueCFT/Lattice/Planar/Physical.lean) 的 `D.local_of_limit`、`D.rigid_of_limit`、`D.straight_of_limit` 和 [Seam](../../output/UniqueCFT/Lattice/Planar/Seam.lean) 的 `D.circleCover_of_limit` 接任意上述记录。关键组成是 [Split](../../output/UniqueCFT/Lattice/GermJoin/Split.lean)、[Regular](../../output/UniqueCFT/Lattice/Planar/Regular.lean)、[Reserve](../../output/UniqueCFT/Lattice/Reserve/Proof.lean) 的正事件与 [Matrix](../../output/UniqueCFT/Entropy/Planar/Basis/Matrix.lean) 的可数矩阵单位。参考密度的倒数记为 `q`，更新投影为 `M(√q) P_out M(√q)`。[Unique](../../output/UniqueCFT/Lattice/Planar/Unique.lean) 给版本及耦合无关性。
* [Equivalence](../../output/UniqueCFT/Entropy/Planar/Equivalence.lean) 的 `represent e` 适用于不同 Hilbert 空间间的复酉等价。[Representation](../../output/UniqueCFT/Entropy/Planar/Representation.lean) 给局域、近似、去缝及刚性变换。取 [Wick.identification](../../output/UniqueCFT/Conformal/Spectrum/Actual.lean) 的逆为 `e` 后，[Reading](../../output/UniqueCFT/Lattice/Planar/Reading.lean) 把时零有界乘法及更新带入重建空间。若每个正半径的圆盘上已知 `N.alg (develop (ball z r)) = represent e (D.net (ball z r))`，则 `D.represent_planeNet_eq` 给全部开片，`D.plane_local`、`D.plane_rigid` 和 `D.plane_cover` 可直接供时空网使用。完成网的圆盘等式见菱形一节。
* [Compact](../../output/UniqueCFT/Entropy/Planar/Compact.lean) 的 `Pulse.compactTests_of_inner` 与 `Pulse.compactTests_of_pieces` 接受任一内紧区域的代数包含，允许用有限组互类空开片的并生成中间代数。几何原稿只对指定的严格类空图和开片说明内部矩阵逼近。[Development](../../output/UniqueCFT/Entropy/Planar/Development.lean) 的 `Pulse.compactTests_develop` 给任意时零开片的因果发展，包含圆盘、尾部和远端截断。[Face](../../output/UniqueCFT/Entropy/Planar/Face.lean) 处理平面被酉或反酉实现的仿射变换。实际脉冲臂见下节。

在 output 内可运行 `./check UniqueCFT/Lattice/Planar/Canonical.lean -DwarningAsError=true` 复核平面合流。`PhysicalContact`、`PhysicalWindows` 中双份有限测试的逼近及全域因果识别由对应分支接入。平面网与 CFT 的全局唯一性是不同的命题。

## 类空截面与扫掠管

[FlatApproximation](../../output/UniqueCFT/Geometry/Pulse/FlatApproximation.lean) 的 `Slice.exists_flat_approximation` 在一个紧集的有限网格上用连续线性泛函对任意两点插值。依次取有限最大值和最小值，保留原图的严格 Lipschitz 常数。[FlatStability](../../output/UniqueCFT/Geometry/Pulse/FlatStability.lean) 的 `flat_causal` 给因果投影仍留在相应开集的近似图。由 [FlatSection](../../output/UniqueCFT/Geometry/Pulse/FlatSection.lean) 和 [FiniteSeam](../../output/UniqueCFT/Lattice/Planar/FiniteSeam.lean)，[Spacelike](../../output/UniqueCFT/Lattice/Planar/Spacelike.lean) 的 `D.compactTests_of_slice` 对任意有此截面的开区域给出紧支撑矩阵测试。无需假设所有有界开时空域都有矩阵逼近。

[ArmCausal](../../output/UniqueCFT/Geometry/Pulse/ArmCausal.lean) 将扫掠半圆族的严格类空图用于整臂。穿过参数域边界时，两段闵氏间隔平方的加权和消去空余零坐标，给出矛盾，见 [ProjectedBarrier](../../output/UniqueCFT/Geometry/Pulse/ProjectedBarrier.lean)。[Tests](../../output/UniqueCFT/Lattice/Planar/Tests.lean) 的 `D.path_tests`、`D.mean_tests`、`D.row_tests` 分别接路径臂、恒速臂和实际行的亚光速条件。

[Tube](../../output/UniqueCFT/Entropy/Pulse/Tube.lean) 由完整半圆和两条侧边确定同一个外边界，两端切开分别给起点盘与右臂、末点盘与逆向左臂的联合代数。两个邻段的拼接由 [Reversal/Gluing](../../output/UniqueCFT/Entropy/Pulse/Reversal/Gluing.lean) 汇合。[Pulse](../../output/UniqueCFT/Lattice/Planar/Pulse.lean) 的 `D.pulse_gluing`、`D.pulse_cuts` 与 `D.pulse_realizes` 接收一个 Wedge.System，保留圆盘识别、时空平移协变、局域性、循环性、框架和真空输入。框架可用 `RailMotion.frames`。另由 [TubeExterior](../../output/UniqueCFT/Entropy/Pulse/TubeExterior.lean) 的 `Speed.outward_exterior_of_seams`，任意路径只需在两条侧边的开区间有局部覆盖即可将整个外圆盘代数放进整管交换子和单臂的联合。此处的局部补缝及圆盘对偶由 rigidity_gap、plane_entropy 等接入。

## 重建与菱形

* [PlanarNet](../../output/UniqueCFT/Conformal/Domain/PlanarNet.lean) 给同一 Wightman 重建上的 `Wick.planeReading` 及 `planeReading_cutoff`。[PlaneCellEnergy](../../output/UniqueCFT/Conformal/Domain/PlaneCellEnergy.lean) 在 $0≤Δ<1$ 证明二维截面小格二点积分界。[PlaneBoundaryLaplace](../../output/UniqueCFT/Conformal/Domain/PlaneBoundaryLaplace.lean) 与 [PlaneBoundaryReal](../../output/UniqueCFT/Conformal/Domain/PlaneBoundaryReal.lean) 给欧氏和实时间插入公式，均已接入 [PlaneBoundary](../../output/UniqueCFT/Conformal/Domain/PlaneBoundary.lean)。
* [CompletedRegion](../../output/UniqueCFT/Conformal/Diamond/CompletedRegion.lean) 定义 `Diamond.Future.completed hμ hR T a` 和 `whole hμ hR`。这里使用磁场网的可加完成。圆盘识别 [Wick.center_disk](../../output/UniqueCFT/Conformal/Spectrum/Center.lean) 对完成网成立，需实平面与磁场网的类空相对局域性，不能直接替换成原始的 `Future.algebra`。[Completed](../../output/UniqueCFT/Conformal/Diamond/Completed.lean) 给有限菱形标准性、未来锥核心、半侧平移及两侧 Fits。
* [CompletedFit](../../output/UniqueCFT/Conformal/Diamond/CompletedFit.lean) 的 `small_inner` 与 `small_dual` 给两枚位移菱形共用的固定平移盒。[CompletedWindow](../../output/UniqueCFT/Conformal/Diamond/CompletedWindow.lean) 的 `shifted_ball` 和 `shifted_bounds` 给中心等式和内外代数包含。前件是 `Wick.center_disk` 所需的 `Completion.PlaneLocal`。

2026-12-15 11:37 UTC。在 output 中以 `./check ../draft/ConformalGapAudit.lean -DwarningAsError=true` 独立复核[二十项入口](../../draft/ConformalGapAudit.lean)，各自只用 `propext`、`Classical.choice` 和 `Quot.sound`。主目标仍以主会话统一核验为准。

## 短边局部费用

2026-12-15 12:02 UTC，按停写通知交接。新增模块均未提交。没有在跑的自有编译。主目标尚未核验。

* [Geometry/Pulse/Short](../../output/UniqueCFT/Geometry/Pulse/Short/) 下 `Platform`、`Flatten`、`Transport`、`Inside`、`Projection`、`Separation` 全部经 `./check` 加 `-DwarningAsError=true` 增量严检。`Room.platform` 给有界平坦上盖，`Platform.F` 只由推进和零旋转、平移构成，`p.inside`、`p.separate`、`p.project`、`p.separate_develop` 给含尾对面的间隔及外侧剖面投影。已把平台参数改为 `platformDepth`、剖面点改为 `profileEdge`，同步改过 direct_ising 的 [Budget.Window](../../output/UniqueCFT/Conformal/Pressure/Budget/Window.lean)。[联合探针](../../draft/ConformalGapJoint.lean) 严过 `Short.Final`、`Short.AnnularSection`、`Short.Bracket`、`Budget.Window` 的共同导入。
* 同目录 `Regular`、`Contact`、`Annulus`、`AnnularSection`、`Minorant`、`Bracket`、`Rest` 全部增量严检。`Remote w g` 为紧支 Lipschitz 的远端有号剖面，`Small w f` 为近端连续非负扰动。`Small.above` 和 `Small.below` 仅对给定楔内点要求选择一个保持该点的 Lipschitz 大/小剖面 `b`。两种选择相互独立。`Remote.slice h hb` 得到通过 `g+b` 的全局严格类空图，环带平坦。`section_split` 把图上因果接触点分成外部、中央和水平环带三类，`Remote.center_forward`、`Remote.center_backward` 给中央的两向归属。`Remote.rest_on_section` 与 `Remote.reserve` 接大侧矩阵测试。
* 未核验的最新[草稿](../../draft/ConformalGapSeam.lean) 没留在 output。首次严检只报 `Wedge.const` 与 `box` 的命名空间问题，已限定名称但按停令未复核。先在 output 跑 `./check ../draft/ConformalGapSeam.lean -DwarningAsError=true`，通过后放回 `UniqueCFT/Entropy/Pulse/Short/Seam.lean`。它定义 `Entropy.Pulse.Aperture.piece N w f = cap (N.alg (opposite f)) (N.alg (leftover w 0))`，含 `exterior`、`inner`、`disjoint`、`rim`。无需为矩形选择精确对偶参数。

下一声明建议 `Aperture.rejoin (D : CutData S) (hh : HorizontalRemoval S.net) (hr : PlanarRigid Ω (planeNet S.net)) (hp : Propagates S.net) (h : Remote w g) (k : Small w f) : join (piece S.net w f) (S.net.alg (leftover w g)) = S.net.cut (g+f)`。这个等式尚未写。证明分两向。

1. `h.retain k` 已给大侧包含。`piece` 的上盖用 `D.dual (h.continuous.add k.continuous) (k.sum_subquadratic h)` 转对偶。要证 `opposite (g+f)` 代数被 `opposite f` 与 `leftover w 0` 生成。用 `N.generate`，逐个点取 `k.below` 给 `b≤f`，对该开楔用 `hp` 传播，取 `h.slice hb`，`OnGraph.below` 给第一坐标负。`section_split` 的外部用草稿 `exterior`，中央用 `h.center_backward` 和 `opposite b ⊆ opposite f`。环带在负半面，故也在外部。
2. 反向逐个点取 `k.above` 给 `f≤b`，对 `region (g+b)` 用同样的 `hp` 与 `OnGraph.above`。外部由 `region (g+b) ⊆ region g` 放入 `leftover w g`，中央由 `h.center_forward`、`region b ⊆ region f` 与 `inner` 放入 `piece`，环带用 `rim`。传播的目标统一取 `N.localRegion T` 和 `N.localRegion_le T`。

两式取 `f=0` 及任意 `f`，再取 `g=0` 各一次，即得真实 `UpperRectangle.before`、`after` 与 [Opening.Result](../../output/UniqueCFT/Conformal/Pressure/Opening/Result.lean) 的 `Budget.added K D v hl ht hh hp hg hf h₀ h₁` 的最后两项。ding 已严过 added 和 negligible。`large := G.net.alg (leftover w g)`，`tests := large`。大侧空间测试用 `h.rest_on_section`、`D.compactTests_of_slice`、`CompactTests.test` 和 `h.reserve.spare`。交换子循环性可用 `develop (box w)` 对外侧的局域性。最后在 `Conformal/Pressure/Budget/Rectangle.lean` 给 `Budget.upper_rectangle`。rigidity_gap 已完成 `Budget.Strong`、`Budget.Moving`、`Budget.Truncate`，预备另接 `Comparison.of_remote`。direct_ising 已有 [Comparison](../../output/UniqueCFT/Conformal/Pressure/Budget/Comparison.lean)，用此实例给预算。`Short.outside`、`Short.box` 请加限定避免与其它几何冲突。

## 续写核验记录

2026-12-15 14:01 UTC。在写。上节的 `Aperture.rejoin` 与矩形拼图缺口已补。下面仅登记本人文件逐个运行 `./check UniqueCFT/…lean -DwarningAsError=true` 的范围，未运行整库、公理审计或 Comparator，未提交。下游协作和其它端的改动以磁盘为准。

* [短边](../../output/UniqueCFT/Entropy/Pulse/Short/) `Seam`、`Rejoin` 已过。草稿另检通过。`Aperture.rejoin` 接至 ding 的矩形预算。`Geometry/Pulse/Station/{Bound,Arc,Cross,Frame,Section,Chart,Attach}`、`Entropy/Pulse/Variation/{Station,Split,SideJoin}`、`Entropy/Pulse/StationSlice`、`Conformal/Pressure/Budget/ArmTests`、`Conformal/Pressure/Variation/Sliced` 已过。得到整条词与标记段新轨道的共同严格图、真实双臂空间测试和 `Variation.Window.sliced` 的新旧段分解。
* [严格导数](../../output/UniqueCFT/Analysis/Rigidity/) `ExtensionScale`、`ExtensionTable`、`Extension`、`InterpolationScale`、`Interpolation` 已过。`Rigidity.strict_of_interpolation` 给闭域点对导数，`Rigidity.extend_strict` 用径向压缩及逐表坐标 McShane 延拓为严格全空间导数。已交分类组。
* [换图](../../output/UniqueCFT/Entropy/Splice/) `Exchange`、`Wing`、`Guard`、`Exterior`、`Cover`、`Reading`、`Compact`、`TightCover`、`TightReading` 已过。rigidity_gap 后将端点改为八分之一，已另检受影响的 `Compact`、`TightCover`。[格点](../../output/UniqueCFT/Lattice/Loop/Splice/) `Tail`、`Bound`、`Same`、`TightBound` 已过。无界余片在共同网格上截成两块有界 CMI，误差用固定窗口的 `exteriorCost`。同比较方向与反向都成立。`Model/Loop/Splice/Bound` 已接双有界物理量上界。
* 第一种接点 p 的 [Station](../../output/UniqueCFT/Entropy/Splice/Station.lean)、同目录 `Support`、`Band` 与 `Lattice/Loop/Splice/{Cut,Retained,Group,Edge,Curve,Region,Select}`、`Model/Loop/Splice/Gate` 已过。`Guard.bridge` 已构造真双站横切。twopoint、gaussian 等用可移动阈值与厚化外翼取得原格单侧上界，最终装配请接 `.splice_control` 等真实输出，旧 `SpliceTransfer` 前件不应重新要求。
* 第二种接点 q 的 [反向窗口](../../output/UniqueCFT/Entropy/Splice/Inward/) `Place`、`Sample`、`Track`、`Slope`、`Outer`，以及 `Lattice/Loop/Splice/Inward/{Charge,Local,Curve,Plan,Location,Strip,Ends,Retain,Valid,TightValid}`、`Model/Loop/Splice/Inward` 已过。`Place.reading` 先把上切圆下方的小薄层放入 B，物理场 `charge_bound` 再将其分给两翼。实际第一层 `p.tightPlan` 保留原点槽和一处真正圆盘，`p.tight_flex_valid` 允许横切阈值变化。第二层 undertaking 与 direct_ising 按 `Vertical p` 翻转原点槽。当前还需接入两层的 `Gate.Admitted` 与真实 `InwardFamily`，依赖 gaussian、euclidean、scale、inversion 等。

## 复弧判据

2026-12-15 14:25 UTC，在写。下列本人文件逐个通过 `./check UniqueCFT/…lean -DwarningAsError=true`，尚未提交。未做联合审计与 Comparator。

* [Inward](../../output/UniqueCFT/Lattice/Loop/Splice/Inward/) 的 `RiseCore` 和 `VerticalGroup` 已过。第二层槽位、组间分离与第一层开核伸缩已分别供给 undertaking、direct_ising。gaussian 已合入 `Model/Loop/Splice/Inward/Transfer` 的 `FixedArmLimit.inward_family`。
* [Arc](../../output/UniqueCFT/Analysis/Rigidity/Arc/) 的 `Curve`、`Coefficient`、`Equation`、`Formal`、`Criterion`、`Matrix` 已过。由主理想定理和素避开得到 `curve`，再以主端 `bad_chart`、inversion 的 `curve_branch`、hankel 的 `separating_jet` 得到 `dependent_of_jets`，不要求被测项非单位。局部代入只依赖有限个形式系数，配合 finite_mixing 的 `linear_compact` 构造同一个矩阵满足全部阶数检验，`formal_dependent` 得到全部反对称项的整依赖。
* 同目录 `Homogeneous`、`Polynomial`、`Approximation` 已过。用 `Word ι n` 编码 n+1 次整依赖方程，各项第一个因子选自 f。以 `System.encode` 和 `System.decode` 构造任意系数环上的有限多项式系统并还原。`approximate_pairing` 条件为 `PreservesConstants` 和任意有限阶的真实 jet 矩阵检验。后续由 [Approx](../../output/UniqueCFT/Analysis/Rigidity/Approx/) 接收敛形式逼近，inversion 对接真实 germ 上盖。

## 逼近与配对

2026-12-15 14:56 UTC，在写。以下均为本人文件逐个 `./check` 严检通过，未提交。整库与 Comparator 由主端处理。

* [Approx](../../output/UniqueCFT/Analysis/Rigidity/Approx/) 的 `WithParameters`、`Preserve`、`Regularity`、`Relabel` 已过。`Approximation.preserves` 把源坐标添到收敛方程组中，逼近到一次项后以上游 `inverse_of_jet` 作收敛回代，取得系数环的 `Arc.PreservesConstants`。主端已接 `Approximation.of_option` 和 `dvd_unit_of_same`。
* [Profile](../../output/UniqueCFT/Lattice/Report/Profile/) 的 `Pair`、`PairLimit`、`PairMap`、`PairScheme`、`Pairing`、`PairReciprocity`、`PairUnit` 及 [Null/Gram](../../output/UniqueCFT/Lattice/Report/Null/Gram.lean) 已过。由格点两点真空配对的每个实坐标极限重组系数代数上的双线性型，得到任意代数映射下的传递和非退化，由 Ward 恒等式得到归一化传递的自伴。实际选取 [Model/Report/Null/PairLimit](../../output/UniqueCFT/Model/Report/Null/PairLimit.lean) 的 `F.stationary_pair` 已过。
* [Spatial/ArcWard](../../output/UniqueCFT/Model/Report/Spatial/ArcWard.lean)、[Ward/Constant](../../output/UniqueCFT/Analysis/Rigidity/Ward/Constant.lean)、[MarkPull](../../output/UniqueCFT/Conformal/Radial/MarkPull.lean)、[WardZero](../../output/UniqueCFT/Model/Report/Profile/WardZero.lean) 已过。归纳基点用真实分离构型的共形初级场 Ward 恒等式。后续优先查 `Model/Report/Spatial/{ArcKernelResidue,ArcGram,ArcZero,ArcReciprocity}`，依赖 `Null/PairMany`、`Spatial/ArcLowerFamily` 等增量缓存。

15:02 UTC，上一节四个末端装配 [ArcKernelResidue](../../output/UniqueCFT/Model/Report/Spatial/ArcKernelResidue.lean)、[ArcGram](../../output/UniqueCFT/Model/Report/Spatial/ArcGram.lean)、[ArcZero](../../output/UniqueCFT/Model/Report/Spatial/ArcZero.lean)、[ArcReciprocity](../../output/UniqueCFT/Model/Report/Spatial/ArcReciprocity.lean) 已全部按相同增量命令严检通过。另按 geometry_gap 委托原样复检 `ArcLowerFamily` 通过。给定 `hu : L.state.PosteriorUnique`，`L.all_ward_zero hμ hcf hL hr hu` 已接全部分离构型的零阶共形归纳，`L.arc_balance_of_ward hμ hcf hL hr hu ha` 由实际低阶标记投影和双线性格点极限把二槽 Ward 律接回有限环。下一步是 inversion、variation 等组正在装配的正阶环插入和 Ward 归纳；本端没有未通过的上述文件。

15:25 UTC，接 reflection 与 geometry_gap 的实物复核。[Null/ProjectedExchange](../../output/UniqueCFT/Model/Report/Null/ProjectedExchange.lean)、[Spatial/ArcCommutator](../../output/UniqueCFT/Model/Report/Spatial/ArcCommutator.lean)、[Contact/Coordinate](../../output/UniqueCFT/Lattice/Report/Arc/Contact/Coordinate.lean) 与 [Null/InnerFrame](../../output/UniqueCFT/Model/Report/Null/InnerFrame.lean) 均按单文件增量命令严格通过，已移除临时诊断设置并复检。前二者将能量三全层的对易关系投到真实标量标记。后二者把内部插入的投影误差化为对称代表上的严格相等。ding 已用 `Contact.interior_coord` 直接接 `Spatial/ArcInnerFrame`，`F.inner_frame` 留作同一层族的通用版本。本人该批无未通过文件，依旧未提交。联合核验及主命题进展以主端记录为准。

## 速度场与边费用

2026-12-15 15:51 UTC。以下本人文件均已逐个执行 `./check UniqueCFT/…lean -DwarningAsError=true` 并通过，尚未提交。未运行整库、联合公理审计或 Comparator。

* [Velocity](../../output/UniqueCFT/Analysis/Rigidity/Velocity/) 的 `CircuitMoment`、`CircuitMomentCurrent`、`CircuitMomentBound`、`CircuitExtra`、`CircuitCalibration` 和 `CircuitEdgeMoment`。给稀疏电流拆分附加有限多个矩坐标。每包保留选定的配对功，逐边保留给定有符号价格的加权功。基于 `moment_current` 的几何压缩与 `moment_split_bounded` 的局部重标供 ssa 等使用。这条支线自身仍需跨尺度误差估计，当前主证明采用速度场与边费用路线。
* [Chain](../../output/UniqueCFT/Analysis/Rigidity/Chain/) 的 `TariffLength`、`TariffFee`、`TariffCharge`。对同端点与异端点分别处理长度导数，再合入 ding 的 `fee_bound` 得 `fee_derivative` 和可直接用于 `Decrease.edgeCost` 的 `fee_cost`。主端的 `TariffDecrease` 已用前者。此批本人无未通过文件。下一步核查该端与真实速度场、局部弱原函数的主端接线。

15:51 UTC，已阅读 `TariffDecrease`、`TariffLocal`、`WeakRelative`、`Selection/ChartFinal`、`Model/UniqueLimit` 与 `Comparator/Unique` 接线。原题同名命题当前直接使用 `UniqueCFT.unique_cft_limit ν`。主端 [增量日志](../check/unique-incremental.log) 已列 `Model.UniqueLimit OK` 和 `Comparator.Unique OK`，仅表示增量检查。正式公理及 Comparator 判定以主端后续记录为准。本人没有运行中的编译进程。
