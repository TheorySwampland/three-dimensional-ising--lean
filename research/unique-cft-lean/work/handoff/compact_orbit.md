# compact_orbit 交接

## 2026-12-15 15:51 UTC 本组收尾

Lacia 已按 Owner 新授权接续，旧 12:01 停写记录及其“下一声明”仅作历史记录。主定理与最终核验由主端统一记录。本端未提交、未改题面、未做全量 Lake 或 Comparator。下列为上次交接后新增，路径均相对 `output/UniqueCFT`。每个列为已核的文件均以 `output/./check … -DwarningAsError=true` 逐文件增量编译。

* `Conformal/Cap/Probe` 的 `Cap.endpoints` 与 `Conformal/Sector/Transfer/Conclusion` 的 `Entropy.Sector.completed_heights` 已严过。另有 `Conformal/Modular/Sector/OpeningRate`、`Model/{OpeningRate,OpeningTurn}`、`Geometry/Sector/WingSlice`，给张臂速度下整臂信息趋零、半转真空运动与共同类空图。独立公理检查 `draft/ClusterEndpointAudit.lean` 通过 15950 个导入、12 个声明。
* `Lattice/Report/Restart/{Secant,Exchange,Noise,Residual,Signal,Estimate,Relative,Marker,Step,Variance,VarianceChange,Power,Gain,Window,Measured,Letter,Record,Radial,Orbit,Even,Slope,Selector,Curve,Rational,Compose,Trim,Smoothed,Center,Vector,Budget,Outcome,Tame,Contractive}` 已严过。实格测量重启、奇偶双探针构造、相对增益变化下二阶估计、全字母收缩前件。正式文件名为 Relative，旧 Reference 仅有未清理的中间缓存。coulomb、landing 接自校准。
* `Lattice/Report/Lift/{Definition,Realized,Support,Width,Test,Interior,Perturb,Overlap,Distance,Sound,Push,Press,Adapt,Stay,Neighborhood,Invariant,Amplitude,Moving,SlopeIntegral,Decay,LevelDerivative}` 与 `Model/Report/RealKernel` 已严过。给出物理仪器核存在、自校准推进、连续扰动、混合联合逼近、标记及字母收缩。 `Lift.Sound.amplitude_contract` 已接 locality 的 `h.encoded_deriv`，无独立导数前件。 `Lift.Fixed.fixed` 按主端要求给存在某增益，`Sound.exists_fixed` 另给以实际 D.gain 更新的固定关系。前次独立检查 `draft/ClusterRestartAudit.lean` 覆盖 14248 个导入、24 个声明，在最终导数装配之前。
* `Geometry/Repair/{Reverse,BackBound}`、`Entropy/Repair/Back` 已严过，给 q 端锚框、球像及固定半径 1/2000 的反选。
* `Lattice/Report/Null/{Difference,Dense,DenseExt,DifferenceTest,Resampling/Delay,Resampling/Shift,Resampling/RegularSpan,Resampling/Invariant}`、`Model/Report/Null/{Truncated,DifferenceOrder,ShiftOrder}` 已严过。对任意坐标在实态闭线性包内的有限环变形 q，`Resampling.extended_shift_of_span` 给不可见空间平移不变，`Readout.span_difference` 给 ht ∧ hk。实基点先通过有限谱截断证明任意实连续读出消去某阶差分，再按增广理想各层提升到有限环，省去逐阶碰撞估计。central 已知接口。
* `Lattice/Report/Arc/ShiftLimit` 的 `MassGrowth.limit` 已严过，给外盒是内盒两倍时多项式放大后的内部快速收敛。`Lattice/Report/Null/OrthogonalFixed`、`Lattice/Report/Arc/{Shift,ShiftRule}` 已严过，给实际逆后验与任意平移换位，同时给实希尔伯特空间正交投影的有限环引理。
* `Lattice/Report/Null/{Relabel,RelabelSpan,Resampling/Relabel,Resampling/RelabelEnergy,Resampling/RelabelProjection}`、`Lattice/Report/Spatial/Relabel`、`Lattice/Report/Arc/{RelabelPanel,RelabelReport,RelabelReverse,RelabelSymmetry,RelabelRule}` 已严过。把自旋翻转、群作用、中心反演的重抽与后验换位接入 `QuotientSymmetry`。实际关联见 `Arc.Posterior.Solved.quotient_spin`、`quotient_spatial`、`quotient_invert`。profiles 给真实 `MenuAction.code_symmetric`。
* `Lattice/Report/Null/Order/{Control,Matrix,Growth,Radius,Cutoff,Lower,Layer,Induction,Correction,Packet,Spectrum,Stationary,Submodule}` 与 `Model/Report/Null/{GaugeOrder,LowPacket}` 已严。给任意低模被去除后的有限环重抽迅速衰减。实基点由早先 `resample_finite` 及 excursion 的 Baire 一致估计。有限环变形利用 `Pj = Pj ∘ Pm`，中间半径 m 取外盒半径 j 的固定整数次根，实层节余一幂，非实层余项只作用于已控制的较低增广层。每个层级可选更大谱截止，无需证明截止随消失阶数线性。实际装配 `Model/Report/Null/{FiniteOrder,FiniteLevels,ShiftFinite}` 已严过，已通知 ssa、full、geometry_gap、locality、central 对接。重检时 `Order/Submodule` 让球面层底空间的加法结构保持一致，解决了 `FiniteOrder` 中直接套通用有限维引理的内核归约超时。
* `draft/ClusterOrderAudit.lean` 已核 15497 个导入和 48 个声明，排除 Challenge 和 Reference，仅 `propext`、`Classical.choice`、`Quot.sound`。14:36 UTC 的 `./layer` 只读检查覆盖当时 8019 个模块。两项都不替代总题的 Comparator。
* `Lattice/Report/Arc/Far/{InteriorBound,InteriorWindow,InteriorGrowth,UniformProject,UniformSpectrum}` 与 `Lattice/Report/Profile/NearProduct` 已严过。 `Arc.Far.interior_growth`、`Spectrum.uniform` 和 `Report.Profile.near_product` 给移动内部读数和短距双点乘积的一致估计。已对接 full、law、ward。
* `Analysis/Rigidity/Curve/{CoefficientSigns,Pseudo,IndexReduce,IndexTests}` 已严过。 `Curve.index_tests` 对任意有界次数、解析系数的两多项式族给 Cauchy 指数的有限解析判号，不除以首项系数。已对接 euclidean、scale、undertaking。
* `Analysis/Rigidity/Velocity/{ScaleObservation,ScaleCloud,ScaleProfile,ScaleHelly,ScaleLogTest,ScaleLog,ScaleLogProfile,ScaleLogFinite}` 已严过。按 plane_entropy 许可在 `BallProfile` 加入固定中心版 `build_center`，保留 `build` 原签名，已复检 `BallProfile`、`BallFinite`、`Ball`、`BallAffine`。任意多个固定数目的同心球及样本的共同中心速度和对数率比较见 `Ball.finite_log_scales`，配合 `helly_groups_space` 已由 scale 合成全部半径对的 `Ball.pair_scales`。direct_ising 的 `ScaleField` 已严过最终对数斜率。跨中心一致选择仍为开口。
* `Analysis/Rigidity/Velocity/{ScaleFinite,ScaleFamily}` 另给无对数项的任意半径版本 `Ball.all_scales_affine`。 `draft/ClusterVelocityAudit.lean` 已严过 15795 个导入和 58 个关键声明，含 `Ball.center_rates`、`Curve.index_tests`、`Arc.Far.Spectrum.uniform`，无 Challenge 与 Reference 导入，公理仅前述三项。不同中心相容、整体速度、原题、最终 Comparator 尚未完成。
* `Analysis/Rigidity/Velocity/{CircuitThresholdStep,CircuitThreshold}` 已严过。弱真前缀允许长度 t 以下的总负功达到 K t 乘其余长弦的流量和。 `Circuit.threshold_rates` 给完整误差上界，variation 已转 Criterion。另一个方向 `Velocity/{CircuitSmooth,CircuitSmoothSum,CircuitOctave,CircuitOctaveWork}` 已严过，`Circuit.octave_bound` 给按长度 dyadic 分层的对数功下界，误差至多 6 倍总运输费。它仍需平滑层符号输入。主端后改接 Grove/Tariff。
* `Analysis/Rigidity/Chain/{WeakAlong,WeakChord}` 已严过。为 harmonic 提供小一致误差原函数沿零集通道的幂次估计 `WeakPrimitive.along` 与弦估计 `WeakPrimitive.chord`，供 Grove/Tariff 的几何装配。15:49 UTC `./layer` 全 8952 文件通过。15:50 UTC `draft/ClusterWeakAudit.lean` 已核 16085 个导入和 67 个关键声明，含 `Grove.vector_field`、`WeakPrimitive.along`、`WeakPrimitive.chord`、`Chain.WeakLocal.center_one`、`Chain.WeakPrinciple.from_euclidean`，公理仅三项，无 Challenge/Reference，独立于总题 Comparator。

## 收尾状态

本端已于 15:51 UTC 完成 137 个正式文件的源码与对应增量缓存时间核查，均存在，缓存均不早于本文件源码。含经 plane_entropy 许可调整的 `Velocity/BallProfile`。未提交、未合并、无在跑编译、本人不再改写。上述时戳检查不替代上游依赖全量核验。备用的 Circuit 弱前缀与平滑层估计尚未构造任意真正分包。Grove/Tariff 装配请接 `Chain.WeakLocal.center_one`、`Relative.hasCenter_of_weak` 及 `Germ.weak_control_of_local`，按主端最新磁盘为准。另须由主端在正式目标执行最终公理与 Comparator；本端未执行。

## 旧交接记录

2026-12-15，Lacia。Owner 指示立即收尾时，所有本人增量编译均已结束，无本代理后台任务。未提交，未改题面，未做全量 Lake 构建或 Comparator。主定理尚未闭合。

## 下一声明

2026-12-15 12:01 UTC 追加。Owner 的 1% 停写通知已到，所有自有编译已回收。最后通过的文件为 `output/UniqueCFT/Conformal/Cap/Directional.lean`。下一步新建 `Conformal/Cap/Probe.lean`，导入 `Conformal.Cap.{Directional,WedgeEndpoint,Axis,Constant,Mean}` 及 `Conformal.Sector.Transfer.Probe`，在 `UniqueCFT.Cap` 给 `theorem endpoints (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hR : IsWightmanReconstruction μ R) (hρ : 0 < ρ) (hL : 0 ≤ L) (hr : 2*ρ ≤ L) : Entropy.Sector.PhysicalEnds hμ hR hL ρ`。scale 等待该定理，并以 `PhysicalEnds.completed` 消去端点。此文件尚未写。

## 未闭合项

* 只剩上述物理端点装配。参考文稿为 research-atlas-cache 同题 `20261211-ising-c4-02-entropy/cap.md` (1)–(2) 及 `20261215-unique-cft/work/fillet-cone.md`。取 G := GNS.Spectrum.completedGround hμ hR，ξ := (timeHeat R).T τ (A (GNS.vacuum R))，x := shiftVector R T ξ，y := pastVector R T ξ。b 直接用 `Cap.shift_wedge_mean` 或 `past_wedge_mean` 中同一个能量/2，q s := Geometry.Cone.mean (charge hμ hR ξ s)，非负由 integral_nonneg 与 `charge_nonneg`。已在 `Cap.Directional` 严检 `forward_gap` 和 `reverse_gap`，前者为 t·(W θ−C θ)=charge ξ (T+t) θ，后者 t·(W (−θ)−C (−θ))=charge ξ (T−t) θ，无需再证明任何群作用。
* 准备一条共用引理，给定 `hv : Admits G x (vertical t)`、`hw : ∀ θ, Regular (GNS.vacuum R) x (face hμ hR t 0 θ)` 及 W 可积，先从 `Geometry.Sector.tilted_le_vertical ht zero_le_one θ`、`cone_anti`、`tilted_zero ht θ` 与 `Cap.cap_wedge t θ` 得竖直菱形包含于截锥包含于楔。用 `Regular.between hv (hw θ) ...` 得所有 θ 的 `Admits G x (tilted 0 t θ)`，`Regular.mono` 给读数≤W，`Entropy.Sector.cap_integrable ht hv hc hi hw'` 给 C 可积。最后用 `Entropy.Sector.capSide_of_mean ht hv hc hi he`。C(θ)=reading G x (tilted 0 t θ)，由 tilted 定义和 sin、cos 的周期得 C 周期。用 `Cap.mean_of_gap ht hw he hc h` 和 `Cap.mean_of_gap_neg ht hw he hc h hW hC`，其中 h 来自 forward_gap/reverse_gap，W 周期用 `Cap.wedge_period`。ht : 0<t 来自 hL.trans_lt ha。q 的可积性对任一 s 也可固定 t=L+1，T=s−t，用 `Cap.integrable_gap`，不需要单独作为 PhysicalEnds 的输入。
* 两端现成接口均由协作者严检并反馈。参见 `Cap.admits_constant hμ hR hρ hτ hA T c hc`、`Cap.shift_axis hμ hR hL hr hτ hA T ha` 与 `Cap.past_axis`、`Cap.shift_wedge hμ hR hρ hτ hA T t 0 θ` 和 `Cap.past_wedge`、`Cap.shift_wedge_mean hμ hR hρ hτ hA T t 0` 及 `past_wedge_mean`。全部取 completed 网。仅需复用，不必重新处理截锥 gap 或反射热向量。几何旋转约定是 `rotate θ = SpatialRotation.turn (Circle.exp (-θ))`。
* 其它分支尚未消去的前件均显式留在声明类型中。称某个中间声明通过不等于唯一 CFT 的整题形式化完成。

## 未合并文件

以下相对 `output/UniqueCFT`，通常省略 .lean。均为共享工作树增量，无本代理提交。上游依赖及主入口由主会话合并。

* `Selection/{Cluster,Connected}`，`Field/{TestWindow,FourPoint,FourPointDefinition,FourPointIntegral}`，`Lattice/{FourPoint,TwoPoint/Test,TwoPoint/TestSum}`，`Lattice/Wiring/*`。TestWindow 已迁至 Field，无旧路径转导。
* `Entropy/Record/*`、`Lattice/Record/*`，实际有限盒平方根态乘积支配和量子经典窄带误差。另有 `Lattice/Strip/Window/Density/Independent{Space,Law,Limit,Indicator,}` 及 `Lattice/Strip/Window/Keep/{TrialPair,Trial}`，对应 `Density.independent` 与 `Germ.outer_restrict`。
* `{Entropy,Selection,Lattice,Model}/FiniteArm/*`，`Lattice/PlaneTrace/{Scale,Pair,Tree,Uniform,Germ}`。后者已给无额外假设的局域非平凡迹。
* `Lattice/Signed/{Statement,Window,Sinh,Bounded,Pattern,Density,Extreme,Minor,Barrier,Parity,Support,Distance,Cost,Replacement,Approximation,SinhApproximation,Cosh,RankOne,SinhLimit,Factorization,Quotient,Determinant,Proof}`，`Lattice/Fusion/{OuterMirror,OuterProduct}`。最终 `UniqueCFT.Mixing.signedDeterminant ν : Mixing.SignedDeterminant ν` 已无额外假设。最初 Pattern、Extreme、Minor 是备选路线，最终从 Fusion.pairApproximation 及有限磁窗展开合流。
* `Lattice/Planar/{ThickDual,SplitGeometry,SplitGeometryJoint}`，含 D.thickDual 和局域分裂的共同缓冲区、间距、联合事件。law 接其余交换和包含。
* `Geometry/Sector/{TiltForm,Tilt,TiltLimit,Wedge}` 及 `Conformal/Cap/{Limit,Angular,Rotate,Unitary,Vector,Shift,Represents,Geometry,Frame,Directional}`。已提供 `Geometry.Sector.tilted_zero`、`tilted_exhaust`、`Entropy.Sector.reading_tilted_limit`、`tilted_measurable`、`cap_integrable`、`capSide_of_mean`、`UniqueCFT.Cap.projection_rotate`、`wedge_rotate`、`Entropy.Sector.Regular.unitary` 、`unitary_value`、`Cap.shift_represents`、`Cap.past_represents`、`Cap.forward_gap`、`Cap.reverse_gap`。其他同目录文件由协作者编写。
* `draft/ClusterCheck.lean` 为查询草稿，`draft/ClusterVerify.lean` 为本代理的独立公理审计。均不从正式证明导入。

## 核验范围

正式文件均在 output 使用 `./check UniqueCFT/...lean -DwarningAsError=true` 增量核过。最近一次 `./check ../draft/ClusterVerify.lean -DwarningAsError=true` 覆盖 14696 个导入、175 个选定声明，排除全局 Reference 与 Challenge，公理仅 propext、Classical.choice、Quot.sound。含最终 signedDeterminant、独立样本切换、ThickDual。同期 `./layer` 检查通过 4135 个文件。之后的 Keep/Trial、SplitGeometry、Tilt 与 Cap 系列仅逐文件严检，尚未追加到审计。共享目录继续变化，上述均为本次运行时快照。
