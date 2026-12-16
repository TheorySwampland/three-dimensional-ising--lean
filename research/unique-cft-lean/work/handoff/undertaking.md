# undertaking 接力

2026-12-15 12:03 UTC，主端依据该组末次回报补录。角色已结束，没有在跑的检查。改动保留在本单元，未提交。

* 末次格点差分入口为 [Lattice.Isolated.Charge](../../output/UniqueCFT/Lattice/Isolated/Charge.lean)。`UniqueCFT.Isolated.transfer_same` 允许两个外域不嵌套，`charge_le_liminf` 在嵌套时给整区上界。有限性靠 [Transfer](../../output/UniqueCFT/Lattice/Isolated/Transfer.lean) 和 hankel 的 [Tail](../../output/UniqueCFT/Lattice/Isolated/Tail.lean)。ward 已把真实输入接到 `Model.Isolated`。不再要求大球以外的独立假设。
* 磁窗入口 `Conformal/Magnetic/HeatDerivative`、`HeatStandard`、`TraceCutoff`、`TraceRapid`、`TraceWick`、`HeatError` 已供 `HeatLeading` 和 `WholeScale`。强极限与能量收敛使用实际同一窗口，固定倍数半径读数的比值由滑动幂控制。`Lattice/Strip/Window/Keep/Exterior` 中原格置换和外部限制已交 ssa。
* 在 output 下可用 `./check ../draft/CurrentIsolated.lean -DwarningAsError=true`。末次实际真空测试仅用三项标准公理，分层检查当时有 4,662 文件。热估计另见 `draft/CurrentHeat.lean`，没有全量复验。
* 本段转移已交付。若继续分工，可接 full 所需 crown 的正距互信息上界，在任意共同钉扎下将分离片覆盖成有限盒并，给关于多边形边数 n 的多项式常数。这是下一研究任务，尚无该声明的证明。

## 2026-12-15 12:50 UTC 续写

前轮待补的共同钉扎、共同弧与柱体几何本轮已填。以下均相对 `output/UniqueCFT/`，共 36 个未合并文件，各自按 `./check ... -DwarningAsError=true` 严过。未重建整库或执行 Comparator，尚未对本轮增量做统合公理审计。

* `Geometry/Crown/Net`、`Entropy/Inner/Crown/Read`、`Lattice/Inner/Crown/{Disk,Fee}` 用先记录护片再记录完整翼的两次望远镜，在任意共同先验下证明 `Geometry.Crown.Layout.exists_fee ν`。真实原格预算 C(1+R/δ)²，小 δ 用局域格点数处理，无格长下限。另一用途 `Lattice/Curve/{Bound,Uniform}` 给不交闭包的有界双窗乘积支配与角度统一的代价上盖，交 gaussian。
* `Entropy/Inner/Crown/{SweepSupport,SweepPatch,SweepGuard,SweepSplit}` 装配 `Layout.Track.body_envelope` 与 `Track.split`。圆弧两侧支撑以角 d/(4N) 偏转得正保护距离。交 ward。 `Selection/Inner/Crown/{Window,Log}` 与 `Lattice/Inner/Crown/Time` 用双向 Fubini 与指数核移位得到 `weighted_of_window_le`、`PolygonLabel.time_seam`，交 full。
* `Entropy/Loop/Column/Proximity{,Layer,Disk}`、`Lattice/Loop/Column/Proximity` 给有限尖端、任意共同钉扎的对数预算 `exists_proximity`。 `Entropy/Inner/Far/{Bridge,BridgeBase,BridgeFloor,BridgeInterior,BridgeDisk,BridgeSlot,BridgeActive}` 给 `actual_valid`、`Valid.joint_B`、`slot_B`、`slot_proximity`、`active_depth` 等。 `Entropy/Inner/Far/{RemoteAnchor,RemoteLocal,RemoteAcross,Remote}` 取四个尖点中最近者，以 `Valid.far_inside`、`far_outside` 给两条远翼费用，允许外侧无界。 `Entropy/Inner/Far/{Fees,Contact}`、`Lattice/Inner/Far/{Fees,Contact,Reserve}` 汇合 C b^(-1/8) 的实际费用、盘臂读数极限及 `supply_smooth`，交 twopoint、coulomb。
* `Entropy/Loop/Corner/{PivotSlice,PivotChangeCore,PivotChange}` 从实际角端图及速度下界给 `Pivot.change`、`change_time`，交 hankel。
* 当前转入 inversion 要求的 `Geometry/Roll/Linear*` 和 `Entropy/Roll/Linear*`，目标原格直线缩径扫动的正向链上盖，见同题 `20261214-absolute-magnetization/work/interior.md` (2) 及回到球冠两段。涉及 `Guard.remoteLoss` 的极限由 geometry_gap 负责，后翼定位由 direct_ising 负责。

## 2026-12-15 13:13 UTC 续写

* 缩径直扫正向链上盖 18 文件已按各文件 `./check ... -DwarningAsError=true` 严过，未合并。相对 `output/UniqueCFT/` 为 `Geometry/Roll/Linear{,Entry,Clock,Area,History,Shadow}` 及 `Entropy/Roll/Linear{Window,Gain,Pay,Loss,Root,Slice,Scale,Sample,Test,Result,Physical,Collar}`。几何小根给首入，Jacobian 为 r(sinθ−κ)。稀疏链只选正速方位，完整扫过历史作条件；初圆仅 a.e. 消去，真实域逐时落在历史和固定探针之并即可。点代价上盖为终端 CMI 的支付密度和 Guard.remoteLoss。已给 `Roll.linearPhysical`、`Roll.linearCollar`、`Roll.shortCollar` 接实际内角和两翼截角的 N 倍 capSample。交 inversion、geometry_gap、euclidean。
* 后续接 `Model/Loop/LinearError.lean`：从 FixedArmLimit.thin_remote 推在 Q.rollLaw 上对任意变时长 h·Q.weight 的同尺度远根误差 o(h)。然后 `Entropy/Roll/LinearProbe*.lean` 给短 collar 两侧旋转放大后通信预算换成 Curve.reading。未进行整库核验。

## 2026-12-15 13:35 UTC 续写

* `Selection/Loop/Linear{Radial,Contact,Time,Law}` 与 `Model/Loop/LinearError` 已严过。`FixedArmLimit.linear_error` 在时间偏移和物理半径上一致，`roll_error` 直接给 Q.rollLaw 卷积下变长度的远根项可积且最终 ≤ εℓ，不需单根误差绝对一致。
* `Entropy/Roll/Linear{Strip,Rotate,Probe,Trail,Normalize,Cost,Curve}` 与 `Geometry/Roll/LinearRear` 已严过。两侧接口 `Roll.probeCollar`、`Roll.linearCurve` 已将条件费用转至实际两侧 Curved reading。后者显式取得正统一长度，已交 geometry_gap、inversion、euclidean。
* `Model/Loop/Roll{Shift,Compact,Charge,Average,Shifted}`、`Selection/Loop/Roll{Sample,Dominated}`、`Lattice/Roll/RollSample` 已严过。`FixedArmLimit.translate`、`translated_radii` 处理 log 固定偏移。`h.bounded_shift hα v B hb` 对所有有界位移序列保持场、饱和与全臂极限。`average_front`、`average_linear`、`average_shrink` 给点态限下 DCT 及端值。`moving_scale`、`integral_of_radii` 把 AtRadius 的好子列转至原序列。尚待 direct_ising 提供 Model/Loop/ForwardTransfer 的 `h.roll_transfer`、`h.straight_transfer` 后，在 Model/Loop/RollDCT 给 `h.front_limit`、`h.linear_limit`、`h.integral_order`、`h.integral_shrink`，按与 geometry_gap 约定消去 hg。先转 `Lattice/Roll/ForwardGuard*` 和 `Model/Loop/ForwardGuard*` 补守护片 Exact，助 direct_ising 接通 Gate 条件。

## 2026-12-15 13:51 UTC 续写

* `Lattice/Roll/ForwardGuard{,Wing,Channel,Bridge}`、`Model/Loop/ForwardGuard{Base,Channel,}` 已严检。双侧 Guard 纯 Exact 由去掉洞后的同一 Gate 在同一对终端计费，`q.guard_exact`、`GNS.countable_guardBase` 交 direct_ising。另 `Lattice/Roll/ForwardFlex`、`Model/Loop/ForwardFlex`、`Lattice/Collar/FlexBand`、`Lattice/Collar/Flex`、`Model/Loop/GuardFlex`、`Lattice/Collar/GuardSeam` 提供弯曲门和大帽/圆带的两种 flex 真实几何、有效性、可测边界、GateOpening 与同步选径，交 direct_ising、inversion。
* `Model/Loop/RollReading`、`Model/Loop/RollDCT` 已严过，front_limit、linear_limit、integral_order、integral_shrink 已消去 AtRadius 好子列，使用 law 的 BentContact 与输入 `∀ τ, FixedArmLimit hμ hR α τ → GNS.UnitAcross hμ hR τ`，待 inversion 提供。交 geometry_gap。本分支不要求单独点态极限。
* `Lattice/Loop/Splice/Inward/Vertical` 已严过，定义 Track.Vertical 和 capRadius；续接第二层垂直反向 Gate 的 line、valid、flex_valid、regions、regular。direct_ising 补真实局部 Track.Vertical，gaussian 补 State 同步与实际可接受条件。仅分文件严检，未合并、未做整体审计，未运行 Comparator。

## 2026-12-15 14:27 UTC 续写

* `Lattice/Loop/Splice/Inward/Vertical{Line,Depth,Room,Cover,Strip,Retain,Valid}` 接第二次外部穿越、二次法向深度、全部切口及厚缓冲，含 flex_valid，已逐文件严检。`VerticalGroup` 由 conformal_gap 接，`VerticalRegions` 和实际 trial 由 inversion 接。第一层另有 `Lattice/Loop/Splice/Inward/{Slot,TightBuffer}`、`Model/Loop/Splice/Inward/{Channel,Opening}`，含收紧翼两条几何余量与 p.tight_opening_dual。旧名 slot 改为 slotArea 由 gaussian 完成重检。无合并。
* `Analysis/Rigidity/Newton/{Radial,Directions,Extract,Root,Choose,Engine,Energy,NormalPair,Kernel,DataPattern}` 已逐文件严检。检测集上取第一支径向项并一次性选横向可逆坐标，避开四扇区端点。经前沿相邻参数共同选择与正规性、欧氏残量返回得到 `Least.low_pair` 和 `near_kernel_three_of_engine`。等待 harmonic 的 `Newton/Resolved` 后将在 `Newton/Rank` 使用其 resolved 和 scale 的 localContraction，得无 Engine 前提的 rank_three 与 near_kernel_three，交 classification。后续还需解除物理核秩条件。
* `Analysis/Rigidity/Approx/{Taylor,TaylorRadius,TaylorReading}` 已逐文件严检。正式有序偏导读数 `taylor_series_read φ h f` 交 law。继续 `TaylorBound` 与 `TaylorEval` 从实解析 germ 给实系数复多重幂级数收敛，以及实输入上的求和值，交 inversion。未参与整库、公理和 Comparator 复验。

## 2026-12-15 14:35 UTC 续写

* `Analysis/Rigidity/Newton/Rank.lean` 已严过，`Least.low_codimension_two`、`rank_three`、`near_kernel_three` 无 Engine 前件，真实 resolved 与扇区拼合已接。交 classification。核维 3 条件仍待独立解除。
* `Analysis/Rigidity/Approx/{TaylorBound,TaylorEval}` 已严过，`conv_taylor`、`eval_taylor`、`real_taylor` 给实解析的正规复幂级数和逐项实系数，交 inversion。
* `Model/Report/Spatial/Ring.lean` 的 `M.admissible_ring G z` 与 `Lattice/Report/Arc/RatioEnergy.lean` 的 `Ratio.regularEnergy` 均已严过。前者从真实平面给任意代数系数的逐分量能量相容和两种对称性，后者从平移单点代价求和推出相容，不需对所有分量统一使用指数率。交 classification、reflection。`Lattice/Report/Arc/TaylorIntertwine` 曾经严过，发现与 rigidity_gap 的 `TaylorNatural` 有重名，已移自写版本到 `draft/UndertakingTaylorIntertwine.lean`，不应再导入。共享版 `TaylorNatural` 已由 rigidity_gap 严过，`Model/Report/Spatial/Taylor.lean` 使用该版。未整库、未 Comparator。

## 2026-12-15 14:53 UTC 续写

* `Model/Report/Spatial/Taylor.lean` 严检通过。经现有共用 TaylorNatural 证明 `M.taylor_restrict`、`taylor_restrict_apply`，受限空间的实际 Taylor 线性算子回到原图。交 inversion。
* `Analysis/Rigidity/Curve/{Select,Generic,Slope,Test,Along,Vertical,Existence,Identity}` 逐文件严检通过。实解析有限族的存在性入口为 `UniqueCFT.Rigidity.sign_select E`、`curve_select E`，无额外前提，支持任意有限维实赋范空间。归纳中以两次斜切截获频繁见证，正规轴上用实 WPT 化为有限多项式，附加严格宽度判号，`stationary` 提取等式，`project` 以有限符号族投影，`lift` 用 Puiseux 回升。Monic、Stationary、Project、Lift 等分别由 plane_entropy、euclidean、compact_orbit、scale、harmonic 准备。交 direct_ising、harmonic、scale。另 `Curve.diagonal_germ`、`jet_germ`、`zero_germ` 从全阶 jet 返回实际邻域，可独立复用。
* 余项在不限维几何的任意长度速度/链的统一选择和实际刚性接通。若已有更新，须查新磁盘。以上未合并、未统一审计、未执行 Comparator，前轮长 Comparator 中断不代表通过。

## 2026-12-15 15:10 UTC 续写

* `Analysis/Rigidity/Velocity/{Halfspace,Threshold,Truncation,Polyhedral,Reversal,Cap}` 已逐文件严检。由实际 `dual` 对偶失败迫使单位向量半空间逆向投影大于 `tension/(4*d)`，`sparse_reversal` 压到至多 d²+d+3 个非负权重点，保 F、梯度范数、所有仿射场的一阶矩。一般单调截断、精确截面力通量、多面体活跃斜率测试已给。交主端、coulomb、compact_orbit。压缩未保持力沿整链变化，统一 `MildSpeed` 尚待证。正接 `Velocity/Radial`、`RadialBend`。未合并，未整库、公理和 Comparator 核验。

## 2026-12-15 15:29 UTC 续写

* `Analysis/Rigidity/Velocity/{Radial,RadialBend}` 已逐文件严检。以 Ball.affine 取每点独立正向近径速度，接相对间隔统一的任意长链，并从归一化 MildDual 给 `mild_variation`，迫使逐顶点半径加权的弯折总量相对边能任意大。
* `Velocity/{ShellBlend,ShellPath,ShellLocal,ShellSample,ShellLarge,ShellWindow,ShellCap,ShellCluster}` 已逐文件严检。对任意标量窗口逐个线性插值，先取对数径向厚壳，再取正交坐标窄片。正式 `Shell.ball_mild` 只需每个非零中心 x 半径 δ‖x‖ 的小簇满足 ε=c_d δ、η=1/8 的 Local 即给整域 MildSpeed 2。反向 `Shell.cluster_failure m` 从真实实解析 F 和速度失败推出任意多互异非零点组成的整条小簇失败链，任意两点相对距离≤δ。固定有限点由 OrderedRates 除公共径向率得到更强的同向选择。交主端与 coulomb。
* `Velocity/CircuitPlane` 按 coulomb 需求严检，降维投影接口 `Circuit.plane E`。仍待统一速度或其它任意维路径接线，核验范围仅本人单文件，未合并，未整库、公理及 Comparator。

## 2026-12-15 15:49 UTC 本端结束

* 主端通知分工齐备，本端完成并停写，无待收编译。新增 `Analysis/Rigidity/Velocity/{ShellLog,ShellDual,ShellFiniteLog,ShellUnit,ShellPacket,ShellArc,ShellBudget}` 逐文件 `./check ... -DwarningAsError=true` 均严过。已核对本端 24 个 Velocity 文件的源码和各自 .olean，未见缺失或源码更新于缓存后者。未改顶层聚合入口，全部未合并，未整库、未公理审计、未执行 Comparator。清单以前节为准，勿导入草稿 `draft/UndertakingTaylorIntertwine.lean`。
* 主要入口为 `Shell.path_dual`（仅 b,l 无径向 a），`Shell.charged_cluster`（按 −∑⟪force,p⟫=1 归一，整簇所有固定容量样本以同一 log‖p₀‖ 作为分母，实际使用 profiles 的 LogBound.shell_log），`Shell.Charge.escape`（任意有界成本小包分解的总对数弦功与对数弧长功都超越任意给定额度），`Shell.obstruction` 与 `Shell.ArcBound.mild`。后者仅需有界路径 J=−bend 的纯几何条件 ArcBound 即给真实解析 F 的局部 MildSpeed 2。ArcBound 本身尚未证，不能报无前件。
* 主线已转 Grove.vector_field 及 Tariff 的弱原函数装配。变比 q_i 想法受 GroveJoin.join 的 2 B D ≤ δ q 限制，项目仍应按主端最新磁盘判断。若后续走几何备线，需真正给 ArcBound 的分解，逐包保 net、cost、size 并总 `Circuit.charge(log duration) ≤ K E`。以上已交主端。
