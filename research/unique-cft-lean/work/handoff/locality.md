# locality 交接

2026-12-15 15:49 UTC。主端指示本角色收束。末项 Analysis/Rigidity/Velocity/CircuitFlowSpeed.lean 未提交，已按 ./check … -DwarningAsError=true 严过，FlowCurrent.charge 与 FlowCurrent.speed 分离总运输费及内点总流价。以下九项及本项共十个 .olean 时间均新于本文件，未留在写内容和运行中进程。若续走 Circuit，仍需控制实际支流总价。Grove/Project 属他组独立路径。

## 链上支流

2026-12-15 15:47 UTC。在 output/UniqueCFT/Analysis/Rigidity/Velocity/ 下未提交的 CircuitBase、CircuitTelescope、CircuitSummation、CircuitLogPrice、CircuitSpanPrice、CircuitSpanWork、CircuitSignedPrice、CircuitTracePrice、CircuitFlowPrice 共九个 .lean 文件均通过本人 ./check … -DwarningAsError=true。未做整库、最终公理与 Comparator 核验，主定理未据此闭合。

* sparse_subsingleton 交 coulomb 接秩归纳。gap_telescope、gap_sum_at、gap_sum 交 harmonic、ding 接按跳点计价。CircuitLogPrice 对非零弦给对数速率的收费，CircuitSpanPrice、CircuitSpanWork 改用沿链的真实长度，零弦无需正下界。CircuitSignedPrice 只收变速不利方向的费用，交 law 接 SignedCurrent.speed。
* trace_charge 允许任意间隙内常数时钟。flow_packet 取流量的负对数作为时钟，扣去一次运输总费后只剩各内点的正部 max 0 ((log ‖流入‖ − log ‖流出‖) * residual)。要接无条件速度仍需控制实际分包的总正部，或另走其他方案。
* Acute 的加强版有二维反例思路，未形式化。取 w₀ = 0，w₁ = 1，直到 wₘ 按复数乘子 2+2i 递推，最后一跳回零。任意承载第一跳的支流在每个点与 w 同向内积非负时均不能提前归零，因为跳向量与跳前 w 的内积为正。同时 w 的每六个连续非零值不共处闭半平面，故支流每五段至少要跳一次。这个思路只涉及 Acute，不排除 Sparse 或整链费用控制。

## 跳和与标量校准

2026-12-15 15:19 UTC。本段新增未提交源码均在 output/UniqueCFT/。已按文件使用 ./check … -DwarningAsError=true 增量核验，无整库、最终公理或 Comparator 判定。

* Analysis/Rigidity/Curve/{Side,Jump}。Curve.jump_sum p 为实多项式所有实根的右符号减左符号之和，用在 Sturm 归约。证明取符号减去截至本点的累积跳量，证明局部常数后以实线连通性比较两端首项。两文件均严过，已交 euclidean。
* Lattice/Report/Arc/ConnectionSum 将真实有限连接矩阵转到任意实坐标后的算子格和。coordinateMark 避开 MarkedPower 的 markOperator，更名后已复检。Lattice/Report/Profile/Calibration 用任意压缩槽上的三能级读数、three_power 与正距余项，得到在整数 j≥1 的 Ward.annulus 校准误差。Model/Report/Profile/ScalarKernel 给 scalarIn、scalarOut、threeKernel、scalarKernel 对应真实标量槽。三者均严过。
* Model/Report/Profile/{ScalarValue,ScalarSample,Calibration} 已严检通过，给 reflection、excursion、landing、variation 对接。未压缩腿的连续性和自旋及立方对称测量的投影等式在 ScalarValue。ScalarSample 消去梯度矩阵所在高环与实际读数所在低环的差异。critical_calibration G hq hc ht ho δ F V hv hM 已把 ssa 的 critical_ward_projected 接入实际标量压缩后的范数误差，hv 为 V 在三以下无投影，hM 为标记降环。Model/Report/Spatial/ArcCalibration 为 CubeChart 上的应用，已严过。L.arc_calibration hμ hcf hL hr b c δ z hz F G hM V hv，供 reflection 的 ArcLeg。

* Model/Report/Profile/{SlotFix,SlotRead} 由 freeSlot 在能级三上的实际标量输入得到任意多点核恰在同一槽换值后的结果。freeSlot_scalar G M hq hp ho hspin hg hℓ x hx v i y 已过，依赖 ssa 的 FreeSlot 与 hankel 的 FixedSlot。
* Model/Report/Spatial/ArcLegEstimate 已严过，CubeChart.arc_leg_of_commutator hμ hcf hL hr b c δ z hz F G hM hC hlow hcomm 把真实标量校准、无穷小恒等式、任意整数偏移取极限合并。hcomm 为 ArcCommutator 的结论，另需真实 Flux。交由 reflection 在 ArcLeg 合并。该文件实检约一分钟，另计排队。Model/Report/Spatial/ArcRealEstimate.lean 的同构实坐标版 L.arc_real_leg_of_commutator 也已严过，供 reflection 的 ArcRealLeg 使用。对后者的旧 rw 草稿曾手动停其单文件核验，后改为 congrArg₂ 传递两端且已实检通过。

## 标记与远端展开

2026-12-15 14:38 UTC。以下模块均为本角色未提交源文件，在 output 下按文件 ./check UniqueCFT/…lean -DwarningAsError=true 严过。核验仅覆盖本人增量。无总构建与最终核验。

* Model/Report/Null/{PosteriorNear,PosteriorSystem,PosteriorMarker} 由真实后验余迹与零空间相合，得到 Q.R 为实际后验，Q.σ 像为重抽不可见空间的连续系统。归一化标记需真实 G 连续性，central 已以 PhysicalMark、EnergyMarker 接上且把闭包张成条件弱化为 RegularEnergy。Model/Report/Null/{JetFamily,FamilyOrder} 将整族各能级标记一并由 JetChart 的有限环固定方程给出，含正交、零空间消去。
* Lattice/Report/Arc/Far/{Bundle,Exterior,MeanError,OuterMark,Entry} 在远离 k 盒的任意多个外标记下按各自原点截断，再将内测量在 k 盒上重抽。Framed.remainder 使 H 的多项式增长幂独立于预期的 R 速降阶，Entry.marks 覆盖任意给定有限矩阵迭代产生的外部归一化。Exterior 曾与 twopoint 同名相撞，已原位恢复并重新严检，twopoint 文件改为 SampleExterior。
* Model/Report/Null/{FarLevels,FarExpansion,FarEstimate,FarMarked} 用真实有限谱及 compact_orbit 的 FiniteOrder，将上述重抽余项实接到全标记系统。far_marked 的 hp : Resampling.RegularEnergy w a q。twopoint 的 FarMarkedSum 已接后续截断格和。
* Model/Report/Null/FamilyLaw 接从同一 F : LevelFamily 的真空归一化标记给平移不变的完整期望，使用 RegularEnergy 与旋转、翻号条件。已严过。

## 刚性、同号余翼与共同记录补段

2026-12-15 14:10 UTC。以下本角色新增或续写源文件均在 output/UniqueCFT/ 原位保留，未提交。已在 output 使用 ./check UniqueCFT/…lean -DwarningAsError=true 逐个严检通过。本角色未跑总构建、公理或 Comparator，不得由此声称最终主定理成立。

* Geometry/Roll/ExteriorUniform 另公开中间接口给 undertaking。Model/Loop/{CommonExterior,MixedAnnulus,CommonDual,PromoteDual,Promote} 给原无界 A 的 h.exterior_transfer_of_exact 与由四个准确混合端得到的 h.promote_transfer，已交 gaussian。有限共同记录所需余下几何及下游恢复由其余角色合并。
* Lattice/Report/Null/{Letter,Covariance}、Model/Report/Null/Letter 在指定报告条件下弥补远侧有界读数对中心改字的敏感度及双场协方差的微观估计，已交 sweep 及 ding。Model/Report/Null/Covariance 属于 ding。
* Lattice/Report/Lift/{Score,RemoteScore,ScoreDecay,SiteUniform,ReadDerivative,EncodedDerivative} 将有限柱对数微分提升为实际编码的 Banach 方向导数。以改字位置为屏蔽中心，处理远端靠近观察盒边界时的单项控制。Sound.encoded_deriv h hk hK hw L 直接返回实际 Projection.instrument，已交 compact_orbit、reflection。LevelDerivative、UniformSum、LogMass 分别由 compact_orbit、reflection、variation 给出。
* Entropy/Repair/Free{Margin,Local,Window,Back,Front,} 在 h : BackPlace.Controls g β b ρ、hw : g.X ≤ 1024*g.d、hd : 64*g.X² ≤ ρ*g.d 下给 Warp.cover h hw hd 及 Warp.back_rest h hw hd，后者是改框后第二端余翼的包含，Warp.window_keep h 为第一端截尾。无需加半径等号，已交主端及 ward。
* Lattice/Report/Arc/{Posterior,Row,PosteriorRow,PosteriorReverse,PosteriorRapid,PosteriorRate,PosteriorTruncate,PosteriorLayer,PosteriorVariation,PosteriorInduction,PosteriorLimit,PosteriorResidue,PosteriorFull,WideFactor,WideBound} 从已对齐整细盒的有限权构造 Rq。Arc.Posterior.solved_report D hu hc ho 用真实 Taylor 报告，条件为 hu : Resampling.realPart B q ∈ D.inputs，hc : Resampling.Compatible w a q，ho : Odd n。非特指报告但余迹匹配时用 Posterior.solved D hu ht hc ho。用有限条件重抽塔，内盒常数项的远端变化由真实临界屏蔽控制，非零阶项通过乘扩充理想元降阶，尾和在各阶快速收敛，得到 ContinuousRows、limit、rapid 与 full_rapid。Posterior.Solved.reverse_residue D h hu ht ho f 与实际 D.reverse 相等。PosteriorRate 中内部辅助引理因与 Bound/Factor 的名字冲突而改名 scaled_jump 后单独重检并成功合并。依赖 Arc/Tower、PosteriorBound、RowLimit、PosteriorBase、Report 分别由 excursion、hankel、plane_entropy、coulomb、sweep 提供。Wide.estimate w a q T l 是半径 n*(j+2) 的真实大盒总变差多项式界。Wide 定义归 reflection，WideTower 归 excursion。WideTransfer、WideLimit 在 14:11 UTC 严过，给实际大盒与对齐盒的共同快速极限。

## 环与共同记录

2026-12-15 13:19 UTC。本角色新增的以下源文件均原位保留，未提交，均在 output 使用 ./check UniqueCFT/…lean -DwarningAsError=true 按文件通过。无整库、最终公理或 Comparator 判定，不能据此声称主定理闭合。

* Entropy/Pulse/Variation/Initial 给 Window.split_old、Window.split_outer。
* Geometry/Roll/Exterior{,Map,Rear,Circle,Angle,Cover,Inset,Frame,Uniform} 给实际后翼的 Möbius 归一化、定量盘像、同角余量、精确性所用后退与微缩、固定反演下的分解，以及正向绕转使用的统一退角。rear_margin 和 rear_cover 要求 d∈[3/2,3]、0<ψ<π、0<x<1/8。inverse_rear_uniform 的角域为 [3π/8,π/2]，其余量对 d 和 ψ 一致。已交 inversion、direct_ising、geometry_gap。
* Entropy/Curve/{Common,Measured,CommonLimit,CommonUpper,FiniteRecord,RecordAtoms,RecordApprox,RecordChannel,RecordLimit,RecordGain}、Conformal/Curve/MixedExterior 从有限经典投影的内逼近、辅助复制、数据处理及量子增量恢复，给出混合端取交连续性和四项互信息的完整电荷。Copy*.lean 为 full 提供。
* Lattice/Curve/{CommonTube,PinBound,CommonLimit} 利用真实格乘积控制和窄带损失，给两个终端及删带后读数的共同收敛夹逼，正距量子端的条件费用有限。共同几何由 law 接。
* Model/Loop/{CommonFour,CommonUpper,Common} 结合 twopoint、sweep 的双混合取极限，law 的精确删减，gaussian 的下界，实际子列上得到 FixedArmLimit.classical_transfer hw hp ha hy hd heA 和 h.common_transfer hw hp ha hy hd heA heY。P、A、Y 满足 Curve.Windows 且 frontier 各有 CurveCover，A 与 Y 的闭包不交，heA、heY 为原始混合端 MixedExact。第二端只测经典时不需要 heY。已交 gaussian。无界 A 未由本角色这一组定理覆盖。

## 新端接续

2026-12-15 12:34 UTC。以下新增模块均在 output/UniqueCFT/，未提交。每个源文件已用 output 下 ./check 路径 -DwarningAsError=true 增量严检。统一构建、公理、Comparator 由主端另审。全部是相关物理前件的证明，不能据此单独宣称主定理已证。

* Geometry/Pulse/{AnchorBox,AnchorRemote,Anchor} 与 Geometry/Pulse/Short/AnchorRoof 解决前次交接的共同图。实际使用更强假设范围，只有内片高度受预设小量限制，远端由投影条件给间距。Short.Remote.anchor_roof 给两倍绝对值的有限帐篷上盖，Anchor.slice、inside、outside 将开口闭包、零线和边框置于同一图并给内部两种开发展的包含关系，供 finite_mixing。
* Geometry/Pulse/RailPieceTail 的 railFrame_outside_tails、railFrame_spacelike_tails 补 law 所需外端。两侧严格半圆条件排除整条尾部，方法为闭带内因果投影的凸性。
* Geometry/Pulse/Short/{AffineRemote,AffineGraph,AffineSlice,AffineRest,AffinePadding} 在全局 Lipschitz、有投影间距、近原点平坦条件下允许非紧支和任意仿射尾。给共同图、截断、外部试验与 direct_ising 所需 affine_padding。Entropy/Pulse/Short/AffineRejoin 的 Aperture.affine_rejoin 是正向重接。Conformal/Pressure/AffineCapture 的 .higher、.lower 供 finite_mixing 的真实测试近似。
* Conformal/Pressure/{AffineGeneration,AffineScreen} 给连续次二次切口与反侧生成全域、经中心环带分隔的测试生成，供 ding 的反向重接。Conformal/Pressure/Opening/Closed 的 box_piece 和 box_closed_over 给规则内框的相对交换子与闭合，供 finite_mixing 的两框选择。

## 前轮记录

2026-12-15 12:01 UTC 按 Owner 指示停写，检查进程均已收束。未提交。以下路径以 output 为基准。

### 前轮交接点

finite_mixing 和 law 已请求 Geometry/Pulse/Anchor.lean，刚读 SliceTilt、SliceUnion、NotchSlice，尚未写入。O 是矩形 u < x < v，0 < y < D。Roof f,g 分别支撑于 Icc (u+δ) (v−δ) 和 Iic (u−δ) ∪ Ici (v+δ)，各 ≤ δ/2。0<δ，2δ<D，u+2δ<v，ht:0<t，t<1。W={z:ℂ|0<z.im ∧ z.im<t*max (f z.re) (g z.re)}。目标 ∃ σ:Slice，plane '' frontier O、tilt ht 0 '' (plane '' closure W)、plane '' {z|z.im=0} 均含于 σ.graph。另 tilted f 的 0<z.im≤t*f z.re 片含于 develop O，g 对应 develop (closure O)ᶜ。可用 Slice.bound_of_margin、Slice.plane_bound、Slice.Bound.union 与 .slice。底边同一倾斜平面，其余边留正裕量。若重启先与同伴确认尚无人接。

## 实际核验与未闭合项

本角色各增量均在 output 用 ./check 对单文件加 -DwarningAsError=true 严检，最近完成 Entropy/Planar/Split/Weight*.lean、Conformal/Cap/Wedge*.lean 及 ReflectionHeat.lean，最后一次 WedgeAffine 通过。未跑全仓构建、总定理或全工程公理审计。Anchor 未动，整体唯一 CFT 由 parent 统筹，不能由以下单项声称完成。无本角色仍在跑的后台。

* Transfer.exists_realization、Realization.germ_limit_of_approaches、Realization.local_kernels、Transfer.germ_separation 处理真实磁窗耦合、移动平面记录投影、双端核及整面条件独立。使用 localGerm，不假设单面线性迹生成全部记录。
* Lattice/Transfer/TwoLimit 真实双侧插入，已由同伴推进 Bilateral 和 Model.PlaneLocality。Conformal/Transfer/TimeWindow、TimeCommute 用三因子热解析延拓。连续端局域代表为 L²，未额外宣称 L∞。
* Conformal/Transfer/HeatBound 有显式 SignedDeterminant 前提，已见同伴在 Magnetic/HeatLeading 使用 Mixing.signedDeterminant ν 消去。Entropy/Planar/Split/Weight 的 exists_split_weight 为 law 的 LocalSplit 供有限事件细分及弱极限。
* Conformal/Cap/WedgeEndpoint 在真实 completedGround 给两端移位热向量的楔平均，WedgeAffine 给 W=B+sP_u−bP_v、B 均值零与 P_u,P_v 方向均值。ReflectionHeat 给反射与热交换。已通知 compact_orbit、gaussian。
* 数学备忘另在 research-atlas-cache/problem/0013-three-dimensional-ising-limit/attempt/20261215-unique-cft/work/locality*.md，属于候选推导，无独立整链核验。

## 未合并文件

以下 git status 快照限本角色写入范围。共享仓若 parent 已合并部分文件则不再显示。
?? UniqueCFT/Conformal/Cap/ReflectionHeat.lean
?? UniqueCFT/Conformal/Cap/Wedge.lean
?? UniqueCFT/Conformal/Cap/WedgeAffine.lean
?? UniqueCFT/Conformal/Cap/WedgeCore.lean
?? UniqueCFT/Conformal/Cap/WedgeDual.lean
?? UniqueCFT/Conformal/Cap/WedgeEndpoint.lean
?? UniqueCFT/Conformal/Cap/WedgeEnergy.lean
?? UniqueCFT/Conformal/Cap/WedgeInner.lean
?? UniqueCFT/Conformal/Cap/WedgePair.lean
?? UniqueCFT/Conformal/Cap/WedgeRay.lean
?? UniqueCFT/Conformal/Cap/WedgeRegular.lean
?? UniqueCFT/Conformal/Cap/WedgeSlope.lean
?? UniqueCFT/Conformal/Cap/WedgeTurn.lean
?? UniqueCFT/Conformal/Cap/WedgeVector.lean
?? UniqueCFT/Conformal/Transfer/Disk.lean
?? UniqueCFT/Conformal/Transfer/HeatBound.lean
?? UniqueCFT/Conformal/Transfer/HeatRatio.lean
?? UniqueCFT/Conformal/Transfer/Standard.lean
?? UniqueCFT/Conformal/Transfer/TimeAnalytic.lean
?? UniqueCFT/Conformal/Transfer/TimeCommute.lean
?? UniqueCFT/Conformal/Transfer/TimeRectangle.lean
?? UniqueCFT/Conformal/Transfer/TimeWindow.lean
?? UniqueCFT/Entropy/Planar/Split/Weight.lean
?? UniqueCFT/Entropy/Planar/Split/WeightCell.lean
?? UniqueCFT/Entropy/Planar/Split/WeightCommon.lean
?? UniqueCFT/Entropy/Planar/Split/WeightDensity.lean
?? UniqueCFT/Entropy/Planar/Split/WeightFinite.lean
?? UniqueCFT/Entropy/Planar/Split/WeightLimit.lean
?? UniqueCFT/Entropy/Planar/Split/WeightWeak.lean
?? UniqueCFT/Entropy/Transfer/Amplitude.lean
?? UniqueCFT/Entropy/Transfer/Average.lean
?? UniqueCFT/Entropy/Transfer/Best.lean
?? UniqueCFT/Entropy/Transfer/Column.lean
?? UniqueCFT/Entropy/Transfer/Common.lean
?? UniqueCFT/Entropy/Transfer/Continuity.lean
?? UniqueCFT/Entropy/Transfer/Convergence.lean
?? UniqueCFT/Entropy/Transfer/Density.lean
?? UniqueCFT/Entropy/Transfer/Dependent.lean
?? UniqueCFT/Entropy/Transfer/Diagonal.lean
?? UniqueCFT/Entropy/Transfer/Direction.lean
?? UniqueCFT/Entropy/Transfer/Draw.lean
?? UniqueCFT/Entropy/Transfer/Exterior.lean
?? UniqueCFT/Entropy/Transfer/FormPair.lean
?? UniqueCFT/Entropy/Transfer/GermClosure.lean
?? UniqueCFT/Entropy/Transfer/GermField.lean
?? UniqueCFT/Entropy/Transfer/GermOverlap.lean
?? UniqueCFT/Entropy/Transfer/Identification.lean
?? UniqueCFT/Entropy/Transfer/Insertion.lean
?? UniqueCFT/Entropy/Transfer/Joint.lean
?? UniqueCFT/Entropy/Transfer/Likelihood.lean
?? UniqueCFT/Entropy/Transfer/Observation.lean
?? UniqueCFT/Entropy/Transfer/Paired.lean
?? UniqueCFT/Entropy/Transfer/Partition.lean
?? UniqueCFT/Entropy/Transfer/Pattern.lean
?? UniqueCFT/Entropy/Transfer/Product.lean
?? UniqueCFT/Entropy/Transfer/Projection.lean
?? UniqueCFT/Entropy/Transfer/RecordOdds.lean
?? UniqueCFT/Entropy/Transfer/Report.lean
?? UniqueCFT/Entropy/Transfer/Representation.lean
?? UniqueCFT/Entropy/Transfer/ShellForm.lean
?? UniqueCFT/Entropy/Transfer/Slots.lean
?? UniqueCFT/Entropy/Transfer/Table.lean
?? UniqueCFT/Entropy/Transfer/Vanish.lean
?? UniqueCFT/Entropy/Transfer/VectorRatio.lean
?? UniqueCFT/Entropy/Transfer/Version.lean
?? UniqueCFT/Entropy/Transfer/WeakSample.lean
?? UniqueCFT/Lattice/Transfer/Annulus.lean
?? UniqueCFT/Lattice/Transfer/Approaches.lean
?? UniqueCFT/Lattice/Transfer/Band.lean
?? UniqueCFT/Lattice/Transfer/Bounded.lean
?? UniqueCFT/Lattice/Transfer/Box.lean
?? UniqueCFT/Lattice/Transfer/BoxAverage.lean
?? UniqueCFT/Lattice/Transfer/Centering.lean
?? UniqueCFT/Lattice/Transfer/Clearance.lean
?? UniqueCFT/Lattice/Transfer/CriticalProxy.lean
?? UniqueCFT/Lattice/Transfer/Cylinder.lean
?? UniqueCFT/Lattice/Transfer/Diagonal.lean
?? UniqueCFT/Lattice/Transfer/DiskLimit.lean
?? UniqueCFT/Lattice/Transfer/DiskPrediction.lean
?? UniqueCFT/Lattice/Transfer/DiskProxy.lean
?? UniqueCFT/Lattice/Transfer/Endpoint.lean
?? UniqueCFT/Lattice/Transfer/Exponential.lean
?? UniqueCFT/Lattice/Transfer/ExponentialMoment.lean
?? UniqueCFT/Lattice/Transfer/Extension.lean
?? UniqueCFT/Lattice/Transfer/Family.lean
?? UniqueCFT/Lattice/Transfer/Far.lean
?? UniqueCFT/Lattice/Transfer/FarBound.lean
?? UniqueCFT/Lattice/Transfer/FreeInsertion.lean
?? UniqueCFT/Lattice/Transfer/FreeShell.lean
?? UniqueCFT/Lattice/Transfer/Full.lean
?? UniqueCFT/Lattice/Transfer/Gaussian.lean
?? UniqueCFT/Lattice/Transfer/Germ.lean
?? UniqueCFT/Lattice/Transfer/Grid.lean
?? UniqueCFT/Lattice/Transfer/GridWitness.lean
?? UniqueCFT/Lattice/Transfer/Half.lean
?? UniqueCFT/Lattice/Transfer/Joint.lean
?? UniqueCFT/Lattice/Transfer/Kernel.lean
?? UniqueCFT/Lattice/Transfer/LikelihoodBound.lean
?? UniqueCFT/Lattice/Transfer/Limit.lean
?? UniqueCFT/Lattice/Transfer/LocalProxy.lean
?? UniqueCFT/Lattice/Transfer/LocalWitness.lean
?? UniqueCFT/Lattice/Transfer/Magnetic.lean
?? UniqueCFT/Lattice/Transfer/Markov.lean
?? UniqueCFT/Lattice/Transfer/MatrixSquare.lean
?? UniqueCFT/Lattice/Transfer/Moving.lean
?? UniqueCFT/Lattice/Transfer/MovingBox.lean
?? UniqueCFT/Lattice/Transfer/Multiple.lean
?? UniqueCFT/Lattice/Transfer/Odds.lean
?? UniqueCFT/Lattice/Transfer/Paired.lean
?? UniqueCFT/Lattice/Transfer/Pairing.lean
?? UniqueCFT/Lattice/Transfer/PlaneWitness.lean
?? UniqueCFT/Lattice/Transfer/Posterior.lean
?? UniqueCFT/Lattice/Transfer/Prediction.lean
?? UniqueCFT/Lattice/Transfer/Probe.lean
?? UniqueCFT/Lattice/Transfer/Proxy.lean
?? UniqueCFT/Lattice/Transfer/ProxyCut.lean
?? UniqueCFT/Lattice/Transfer/ProxyDirection.lean
?? UniqueCFT/Lattice/Transfer/ProxyLimit.lean
?? UniqueCFT/Lattice/Transfer/ProxySquare.lean
?? UniqueCFT/Lattice/Transfer/Radial.lean
?? UniqueCFT/Lattice/Transfer/Reading.lean
?? UniqueCFT/Lattice/Transfer/Readout.lean
?? UniqueCFT/Lattice/Transfer/Realization.lean
?? UniqueCFT/Lattice/Transfer/RecordSpace.lean
?? UniqueCFT/Lattice/Transfer/Remote.lean
?? UniqueCFT/Lattice/Transfer/Replacement.lean
?? UniqueCFT/Lattice/Transfer/Resample.lean
?? UniqueCFT/Lattice/Transfer/Retained.lean
?? UniqueCFT/Lattice/Transfer/Retreat.lean
?? UniqueCFT/Lattice/Transfer/Screen.lean
?? UniqueCFT/Lattice/Transfer/Sensor.lean
?? UniqueCFT/Lattice/Transfer/SensorAnnulus.lean
?? UniqueCFT/Lattice/Transfer/SensorProxy.lean
?? UniqueCFT/Lattice/Transfer/Separation.lean
?? UniqueCFT/Lattice/Transfer/Shell.lean
?? UniqueCFT/Lattice/Transfer/Sides.lean
?? UniqueCFT/Lattice/Transfer/Signal.lean
?? UniqueCFT/Lattice/Transfer/Signed.lean
?? UniqueCFT/Lattice/Transfer/SingleProxy.lean
?? UniqueCFT/Lattice/Transfer/Slot.lean
?? UniqueCFT/Lattice/Transfer/Smoothing.lean
?? UniqueCFT/Lattice/Transfer/TileWindow.lean
?? UniqueCFT/Lattice/Transfer/TwoBox.lean
?? UniqueCFT/Lattice/Transfer/TwoCritical.lean
?? UniqueCFT/Lattice/Transfer/TwoCut.lean
?? UniqueCFT/Lattice/Transfer/TwoEnds.lean
?? UniqueCFT/Lattice/Transfer/TwoLimit.lean
?? UniqueCFT/Lattice/Transfer/TwoSample.lean
?? UniqueCFT/Lattice/Transfer/TwoSided.lean
?? UniqueCFT/Lattice/Transfer/UnitProxy.lean
?? UniqueCFT/Lattice/Transfer/Version.lean
?? UniqueCFT/Lattice/Transfer/Witness.lean
