# scale 交接

## 本轮进度

2026-12-15 14:37 UTC。以下均指本单元 output/UniqueCFT 的新增或接续文件，未提交。此处只报本端逐文件 `./check 路径 -DwarningAsError=true`，主端另作聚合、独立内核和 Comparator。上一轮“未写”的高度总装已由 compact_orbit 完成。本轮主定理状态以主端记录为准。

* `Geometry/Sector/Wing{Margin,Boundary,Shadow}` 证 `Geometry.Sector.Wing.inner_shadow`，由角余量与因果屏障捕获最终处处图的内部开集，central 给外沿图和接线。
* `Model/MaskedSaturation` 给 `GNS.saturation_of_budget` 与 `GNS.ray_of_saturation`。 `Model/Secant{Price,Estimate,Budget}` 接主端的 IsolatedSecant 与 direct_ising 的 FiniteBudget，`GNS.costs_of_secant` 供实际 IsolatedCost、ThinControl 及 Short.Budget。
* `Geometry/Kelvin`、`Lattice/Planar/PatchKelvin`、`Entropy/Contact/Mobius`、`Model/PlaneConj` 给 `GNS.fractional_of_record_kelvin`。草稿 `draft/ScaleKelvinCheck.lean` 只列已用引理，不计入库核验。
* 单环九接触，`Model/Loop/ContactLimit` 证明 `GNS.unit_contact_cuts`，finite_mixing 的 ContactDifference 已用其接 `FixedArmLimit.contact_difference_limit`。几何与直臂转移均已消去，未留下任意 Gate 假设。所属 `Lattice/Loop/Contact{Boundary,Separation,Window,Scale,Quarter,Law,Ratio,Line,Uniform,Normal,Strip,Gate,Cover,Circle,Port,Seam,Board,Hole,Region,Retain,Group,Valid,Mark,Bridge,Allowance,Refine,RefinedRegion,RefinedBridge,Corridor,CorridorInset,Excavate,Portion,PortionOpen,Growth,Support,State,Lane}`；`Model/Loop/Contact{Exact,Distance,Edge,Puncture,Opened,Excise,Central,OpeningFlex,Chart,Limit}`。按主端要求将 `ContactResize`、`ContactFamily` 从 Lattice/Loop 移至 `Conformal/Loop/`，旧缓存保留，直接下游 ContactExact、ContactChart、ContactLimit 复检通过。
* 反凹切口，`Lattice/Loop/Splice/Inward/Tight{,Boundary,Shape,Move,Fill,Inset}` 及 `Model/Loop/Splice/VerticalExact` 证 `p.tight_vertical`、`p.tight_trial_closure`、`h.core_regular p` 与 `h.core_corners p`。上、下圆约束在翼根线性松弛，四种取舍有同一个收缩中心。已交 ssa、gaussian、finite_mixing、undertaking，实际开口由 ssa 接。
* `Analysis/Rigidity/Newton/Sector{,Square,Flow,Data,Bound,Glue,Cone,Chart,Contraction}` 与 `Newton/LocalDrop`，给 `Newton.localContraction a hv hz ht hr` 及 `punctured`、`local_drop`。四扇区共用最大范数，角参数插值在相邻角处以线性余量恢复普通缩放，故全锥 Lipschitz；direct_ising 供插值和短路 SectorAngle、SectorPath、SectorEscape，harmonic 与 undertaking 负责解析源头。
* `Analysis/Rigidity/Approx/Evaluation`、`Approx/Realize{Term,Ring,Analytic,,Axis,Partial,Injective}`、`Arc/FormalColumn`。给 `Approx.realize σ` 到零邻域复值函数芽之环嵌入、绝对齐次展开、解析代表、逐项偏导、按次数归纳恢复系数以及 `Arc.scalar_column` 正式 Jacobian 等式。inversion 已用于 Arc.Analytic，undertaking 给反向 Taylor。与 Taylor.letter 重名的临时小引理已改并复查。

* `Analysis/Rigidity/Gradient/{Ideal,Exponent,Estimate,Real}`，`Gradient/Real.lean` 给 `Arc.gradient_real b h hz hp`，以 Artin 逼近将形式 Jacobian 理想幂关系下降到解析系数，在给定基底实际求值以算子范数吸收每个方向。N 次幂落在 N+1 理想幂推出实指数 (N+1)/(N+2)，含 N=0。形式幂关系由 gaussian 组处理。

## 后续增量

2026-12-15 15:48 UTC。以下均为 output/UniqueCFT/Analysis/Rigidity 内未提交文件，已按本端逐文件严格增量检查，仅本端进度。

* `Curve/{AnalyticPoly,RootFilter,RootSearch,RootCauchy,RootTests}`。有限解析系数多项式族在原点闭合于乘积与导数。递归分离实根上的符号，借 euclidean 的 index_query、compact_orbit 的 index_tests 给 `root_tests`。已接 Curve.project 及解析曲线选择。
* `Velocity/{Coordinate,Points,Fixed}` 给 `Velocity.fixed_points`。每个固定有限样本有速度及严格径向收缩、长度收缩、残量导数非正。速度常数和球半径依赖样本数，非任意长链统一结论。
* `Velocity/{Refine,RefineShape,RefineJoint,RefineHelly,RefineBody,Thin,ThinShape,ThinJoint,ThinBody}`。用乘积 Helly 逐层细化 `body` 和 `link`，标准与近共线版本均能处理固定深度和固定多点。 `Velocity/{ScaleCandidates,ScalePairHelly,ScalePair}` 将有限有序同心球探针提升到所有半径对。`Velocity/{StageFiber,StageRates,LogRefine}` 给 `log_refine`，所有旧点和新点弦可沿同一对数半径 Blend 延拓且保剩余层数。
* `Velocity/{CircuitFixed,CircuitShell,CircuitGlobal,CircuitEdgeAmount,CircuitEdgeTest}`。壳内 `Circuit.shell_fits` 统一弦长速率，全域 `Circuit.global_fits` 统一按端点较大半径归一的 `logRate`。`negative_work` 给无速度时的每个稀疏分解的工作严格负界，`LogCompression.mild` 仍需纯几何分解，属旧备选路线。
* `Velocity/{GroveTerminal,GroveVectorTerminal}` 为正在接通的树形速度路线。`vectorTerminal_iff` 精确等价于平方残差对数导数下界及向量导数范数控制。`K_leaf_vector` 误差仅 δr 乘各自导数范数。rigidity_gap 已接运动，reflection 样本，landing 和 profiles 负责无穷投影与按残差冻结。后续 Chain/Tariff 及主定理以主端最新分工与盘面为准。没有运行全库、独立内核或 Comparator。

## 上轮记录

工作树保留原位，未提交，未改 comparator 或上游。下列路径相对 output/UniqueCFT。所有开发按单文件 ./check 路径 -DwarningAsError=true 增量核验，不代替统一 Lake 或 Comparator。没有本角色后台任务。

## 当前端点

* Conformal/Sector/Transfer/Heights.lean 已严过 `Entropy.Sector.PhysicalEnds.of_tube h hρ hp hd ht`，从真实重构场得到 `Diamond.Future.CompletedHeights hμ hR hL ρ`。h 是 Probe.lean 中的 `PhysicalEnds hμ hR hL ρ`，hρ 是 2*ρ≤L，hp 是 Pulse.Propagates G.net，hd 是 Modular.Sector.DiskLaw G，ht 是 ∀ u v, 0<u → 0<v → G.net.alg (tube u u v) = G.net.cut (quad u⁻¹)，其中 G := GNS.Spectrum.completedGround hμ hR。
* 下一声明为尚未写的 Conformal/Sector/Transfer/Conclusion.lean 中 `Entropy.Sector.completed_heights hμ hR hρ hL hr hp hd ht`，hρ:0<ρ，hL:0≤L，hr:2*ρ≤L。导入 Heights 与 compact_orbit 接手的 Conformal.Cap.Probe，构造 `have h : PhysicalEnds hμ hR hL ρ := by intro t ht A hA; exact Cap.endpoints hμ hR hρ hL hr ht hA` 后用 h.of_tube。停写时 Cap.Probe 尚待交付，需核对实际参数。GNS.physical_propagation 与 BalancedTangent.shared ... .2.2 供 hp 与 ht，衔接须在 Model 层。DiskLaw 由 central 侧上游补。此处不宣称无条件唯一。
* Sectorcut 至两盘传递在 Conformal/Sector/Transfer/{Corners,Panel,Clip,Angular,Probe,Heights}，Geometry/Sector/Transfer/{Extend,Disk,Panel,Flatten,Both,Gain,Limit}。同目录 Invert* 为 full、Tail 为 gaussian。以局部扰动等价证明 H(Q∧d)→H(Q)。有界 valuation 逐级延拓到倾斜和竖直抛物线，其他无界轮廓无需识别物理值。
* Geometry/Cone/Angular/{Data,Branch,Stack,Oscillation,Pair,Limit} 直接按相对角二分，max/min 两侧振幅折叠，未归一的等角和差始终不超过首末读数差。由此获精确 EqualMean，免造二维高度测度。Geometry/Cone/Cap 抽出 EqualMean.tilt_limit，Axis 将 HasCap 改为 Abel 推导所需的三个标量条件，保留旧入口 HasCap.of_heights。Conformal/Diamond/ConeComparison 接真实纵臂读数。以上均严过，draft/DilationSector.lean 审计到 PhysicalEnds.completed，21 项、14478 imports，仅三标准公理，不含随后 Heights。

## 已交付增量

* Conformal/Magnetic/Law{Moment,Dilation,,Ordered,Germ,Words} 以 Ising I 采样 L² 主控排除接触项，`Magnetic.scale_of_time_ordered hμ hK h` 从正时间顺序全部阶齐次推出伸缩律；LawGerm 及 LawWords 给不同子列等律/换单位。draft/DilationMagnetic.lean 14 项、13163 imports。
* Lattice/Fusion/Leg/{Regular,Reverse,Dose,Mass,Cosh,Shell,EvenShell,Box,Bounds,Density,Gap,Placement,Far,Selection,Walk,Response,Remote,Mirror,Uniform}，Read 属 plane_entropy。exists_leg_bounds、sinhLeg_mirror、window_box_dose 已交 ding。draft/DilationFusion.lean 27 项、13440 imports。
* Entropy/Inner/Saturation、Lattice/Inner/Saturation、Selection/Kernel/{Measure,Radius} 由试探窗经饱和转完整臂和统一半径抽取，保留 PolygonLoss 与实际网的假设。draft/DilationInner.lean 26 项、13570 imports。
* Lattice/Overlap、Observation/Overlap、Conformal/ObservationBoundCell* 已交单片协变分支。draft/DilationOverlap.lean、DilationCells.lean 分别 23、15 项。
* Analysis/Multiplicative*、Analysis/Sampling、Limit/Dilation*、Lattice/TwoPoint 中点态核、轴向幂与斜率、Model/SpinExponent 已交主端。Comparator 的辅助命题检查由主端负责。

草稿审计只用 collectAxioms 与导入检查，仅三标准公理，无 Reference 或 Challenge。未做全量核验。
