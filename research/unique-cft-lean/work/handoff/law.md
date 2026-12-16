# law 交接

2026-12-15 12:01 UTC。以下文件已通过单文件增量检查。整个目标和剩余假设见[核验状态](../STATE.md)与[观测路线](../OBSERVATION.md)。所有路径相对 [UniqueCFT](../../output/UniqueCFT/)。

## 场律

* [Field/Law](../../output/UniqueCFT/Field/Law.lean) 和 [Field/Characteristic](../../output/UniqueCFT/Field/Characteristic.lean) 从一维边缘或紧支测试的特征泛函确定场律。用 Hermite 坐标识别可测场和有限维分布。
* [Field/MomentDeterminationPositive](../../output/UniqueCFT/Field/MomentDeterminationPositive.lean) 与 [Field/CharacteristicCosine](../../output/UniqueCFT/Field/CharacteristicCosine.lean) 对真实方差归一化的极限律只需非负紧支测试的偶矩或余弦读数。[Field/MomentDeterminationCriterion](../../output/UniqueCFT/Field/MomentDeterminationCriterion.lean) 给正源 Laplace 收敛与全极限存在的等价条件。要用此路仍需证明读数收敛。
* [Conformal/Characteristic](../../output/UniqueCFT/Conformal/Characteristic.lean) 的 `CharacteristicTimeWard.smeared` 通过逐方向求导和极化把单窗正弦方程变成任意重叠的混合矩方程。

## 有限观测

* [Observation/MaskLogWitness](../../output/UniqueCFT/Observation/MaskLogWitness.lean) 从逐次替换、变形、余弦和混合估计组装 `MaskedLog.gridWitness`。任意优先序平均望远镜、镜面、校正项和误差见同目录的 `Order`、`Telescope`、`Priority`、`Mask` 系列。
* [Observation/MaskSpaceJoint](../../output/UniqueCFT/Observation/MaskSpaceJoint.lean) 构造兼容所有掩膜、镜面及辅助测试的有限 Gaussian 空间。[Observation/MaskMirrorLaw](../../output/UniqueCFT/Observation/MaskMirrorLaw.lean) 从有限自旋边缘与噪声保测性得到奇偶性。[Conformal/ObservationBoundChartRead](../../output/UniqueCFT/Conformal/ObservationBoundChartRead.lean) 给实际读数的 `hg.readsLocal`。
* [Lattice/Even/WickLimit](../../output/UniqueCFT/Lattice/Even/WickLimit.lean) 以 Wick 匹配积给任意阶格点矩的共同 L² 上盖。[WickReadoutBound](../../output/UniqueCFT/Lattice/Even/WickReadoutBound.lean) 给任意子乘积的二阶矩控制。接 [Moment](../../output/UniqueCFT/Lattice/Even/Moment.lean) 的实际逐点极限。
* [Conformal/ObservationBoundChartLog](../../output/UniqueCFT/Conformal/ObservationBoundChartLog.lean) 的 `hg.local_log_zero F hK hs c S j` 严格证明全局限制图与精确重定心图在真实掩膜输入下的对数误差趋零。前件 `hK : RepresentsSeparatedMoments μ K`、`hs : SimilarityCovariant Δ K`，后者可从同一子列极限的伸缩协变推出。全域相对窗口的屏蔽上盖另由 full 汇总。[ObservationBoundChartProjection](../../output/UniqueCFT/Conformal/ObservationBoundChartProjection.lean) 把局部投影内积化为裸窗口掩膜。
* [Observation/MaskSplit](../../output/UniqueCFT/Observation/MaskSplit.lean) 的 `splitWindow` 将任意有限维 L² 子空间等距嵌入外部和内部空间的 Hilbert 积，不要求其对任意掩膜封闭。[Conformal/Deformation/PatchSpatial](../../output/UniqueCFT/Conformal/Deformation/PatchSpatial.lean) 和 [PathSpatial](../../output/UniqueCFT/Conformal/Deformation/PathSpatial.lean) 在原始有限盒上将内阵列与真实输入的 Gram 矩阵识别为同一归一化补片的积分。保留体积平方根和 `cellScale` 在权重内，局部背景由窗口外延零处理。[PhysicalInput](../../output/UniqueCFT/Conformal/Deformation/PhysicalInput.lean) 给全局掩膜、shift、局部掩膜三族真实输入及格点覆盖。

## 核验

在 `output/` 用 `./check UniqueCFT/Conformal/Deformation/PhysicalInput.lean -DwarningAsError=true` 等增量验证。用 `./check ../draft/LawCheck.lean -DwarningAsError=true` 检查抽样依赖，目前六十四条端点至多使用 `propext`、`Classical.choice`、`Quot.sound` 三项。用 `./layer` 核对层序。独立抽查不能代替总入口的统一构建与 Comparator 核验。无待修编译错误，未提交。

## 平面去缝

与 conformal_gap 的 [Planar.System](../../output/UniqueCFT/Entropy/Planar/System.lean) 和 [Planar.Records](../../output/UniqueCFT/Lattice/Planar/Records.lean) 共用同一体场测度和整面 germ 的复 L²。[Contact.Seam](../../output/UniqueCFT/Entropy/Contact/Seam.lean) 的 `CircleCover` 已接实际场。下述路径避免了旧稿中对条件 Hilbert 空间逐纤维分解的要求。

* [SeamDensity](../../output/UniqueCFT/Entropy/Contact/SeamDensity.lean) 用实值逆密度 q 和 `Reference` 表达重采样。对于大更新 U⊂V 与小更新 B⊂C，若 B⊂U 且 C⊂V，[SeamFactor](../../output/UniqueCFT/Entropy/Contact/SeamFactor.lean) 的 `NestedRecords.factor` 给 q(U,V) E[q(B,C) ∣ V] = q(B,C) E[q(U,V) ∣ Bᶜ]。因而对任意向量，先乘第一个条件均值的平方根再代入小投影的固定向量等式，等价于把大更新的校正向量拿去检验是否只读 Bᶜ。
* [SeamProjection](../../output/UniqueCFT/Entropy/Contact/SeamProjection.lean)、[SeamWeight](../../output/UniqueCFT/Entropy/Contact/SeamWeight.lean) 和 [SeamUpdate](../../output/UniqueCFT/Entropy/Contact/SeamUpdate.lean) 将这些小投影检验取交，用交换子不变性恢复大投影。[SeamEvent](../../output/UniqueCFT/Entropy/Contact/SeamEvent.lean) 与 [SeamReading](../../output/UniqueCFT/Entropy/Contact/SeamReading.lean) 从事件生成局部有界乘法。[SeamCover](../../output/UniqueCFT/Entropy/Contact/SeamCover.lean) 只保留经典的联合生成和外部资料取交。
* [SeamIntersect](../../output/UniqueCFT/Entropy/Contact/SeamIntersect.lean) 的 `Reference.intersect_real` 在正距的两片上把逐个忽略合成同时忽略。[SeamLocal](../../output/UniqueCFT/Entropy/Contact/SeamLocal.lean) 和 [SeamRecovery](../../output/UniqueCFT/Entropy/Contact/SeamRecovery.lean) 先将向量乘 q 和任意外部事件，再条件投影到有界 V。若有界窗内的所有这些投影只读 V∖U，就能恢复原向量只读 Uᶜ。因此不需假设无界 germ 对区域的上连续性。
* [Planar.SeamFinite](../../output/UniqueCFT/Lattice/Planar/SeamFinite.lean) 对有缓冲的有限片归纳。[SeamTile](../../output/UniqueCFT/Lattice/Planar/SeamTile.lean) 用正距小更新覆盖退缩方格。[SeamGrid](../../output/UniqueCFT/Lattice/Planar/SeamGrid.lean) 和 [SeamLimit](../../output/UniqueCFT/Lattice/Planar/SeamLimit.lean) 先固定网格令格缝趋零，再让原来的圆周与更新域边界的邻域宽度趋零。各步只需有限曲线的 `LocallyGenerated.union_curve_le`，此处与 full 的 [GermJoin.Window](../../output/UniqueCFT/Lattice/GermJoin/Window.lean) 对接。

[SeamRemove](../../output/UniqueCFT/Lattice/Planar/SeamRemove.lean) 和 [Seam](../../output/UniqueCFT/Lattice/Planar/Seam.lean) 给出 `D.circleCover_of_limit (ν := ν) hμ r`，只需真实子列极限及 `D : Records μ`。

## 平面尾定位

[TailLimit](../../output/UniqueCFT/Lattice/Planar/TailLimit.lean) 的 `Exhausts.localize` 证明，当平面区域 Wₖ 在各固定圆盘内最终等于 U，若向量在所有 Wₖ 可读，则在 U 可读。各区域的边界须有有限曲线覆盖。证明对每个固定 k 先取格点投影，再沿恢复误差趋零的慢对角选 k。用 [GermExterior](../../output/UniqueCFT/Lattice/Strip/Window/GermExterior.lean) 的统一远场界识别对角投影的极限。
[Tail](../../output/UniqueCFT/Lattice/Planar/Tail.lean) 的 `u.tail`、`u.tail_memLp` 和 `u.tail_complex` 将上一步应用于每个正距外部更新都不影响的量，得到它只读原窗口，前提只需真实弱极限。接口交给 plane_entropy 的近似对偶。

## 类空图

* [CurveClosure](../../output/UniqueCFT/Lattice/Planar/CurveClosure.lean) 与 [Curve](../../output/UniqueCFT/Lattice/Planar/Curve.lean) 将单圆去缝推广至每个有界窗内有有限曲线覆盖的缝，整体区域可无界。[CurveTransfer](../../output/UniqueCFT/Lattice/Planar/CurveTransfer.lean) 和 [CurveFrame](../../output/UniqueCFT/Lattice/Planar/CurveFrame.lean) 通过同一酉变换下逐盘一致把此性质送入时空网。
* [SliceCone](../../output/UniqueCFT/Geometry/Pulse/SliceCone.lean)、[SlicePropagation](../../output/UniqueCFT/Geometry/Pulse/SlicePropagation.lean) 与 [Propagation](../../output/UniqueCFT/Lattice/Planar/Propagation.lean) 从水平片传播到任一严格 Lipschitz 类空图。所需的平移协变与同一盘网识别由外部提供。[SliceCausal](../../output/UniqueCFT/Geometry/Pulse/SliceCausal.lean) 给紧集的闭因果投影紧性。[FiniteSeam](../../output/UniqueCFT/Lattice/Planar/FiniteSeam.lean) 对有限个分别可水平化的紧缝逐段归纳，包含交点。
* [ArmSlice](../../output/UniqueCFT/Geometry/Pulse/ArmSlice.lean) 的 `exists_slice_cap` 在 K ≥ 0、KR < 1、轨道斜率 b 为 K-Lipschitz 且 c′ = 2b 时构造覆盖左右任一臂帽曲面的整张严格类空图。定量证明见同目录 `ArmSlope`、`ArmWidth`、`ArmElapsed` 和 `ArmPair`，并使用 full 的 `ArmDrift`、`ArmQuadratic` 与 `ArmMinkowski`。臂域的因果投影由 conformal_gap 处理。

## 中间 I 型因子

[Lattice/Planar/LocalSplit](../../output/UniqueCFT/Lattice/Planar/LocalSplit.lean) 的 `D.localSplit (ν := ν) hμ` 在真实平面网实现 `TypeI.LocalSplit D.net`。对任意开集 U、V，若闭包 U 紧且含于 V，则两代数间存在 I 型因子。允许空 U 和无界 V，无边界正则性要求。[Rejoin](../../output/UniqueCFT/Lattice/Planar/Rejoin.lean) 把这条定理接入环域和轨道拼接。

* [SplitGeometryJoint](../../output/UniqueCFT/Lattice/Planar/SplitGeometryJoint.lean) 与 [SplitStage](../../output/UniqueCFT/Lattice/Planar/SplitStage.lean) 给出内片 i、环带 j 与外片 k。i 与 j 共享参考环 E，更新各自的核。记 Z 为 k 的外部，F 为 k 的参考环。两更新同时不影响的读数恰在 E 与 Z 的联合记录中。
* [Split/Entry](../../output/UniqueCFT/Entropy/Planar/Split/Entry.lean) 从双交换子论证 k 的压缩系数只看 F。[SeedEntry](../../output/UniqueCFT/Entropy/Planar/Split/SeedEntry.lean) 将内片与环带两更新作用在 k 的参考向量上，得有上下界的正系数 u。[Weight](../../output/UniqueCFT/Entropy/Planar/Split/Weight.lean) 用 E 与 Z 的实格双向比较，在 E、F 上构造有界正权 W，使对所有 E 读数 f 均有 E[f(Wu)² ∣ Z] = E[f]。这是对乘积表示所需独立性的算子实现。
* [Anchor](../../output/UniqueCFT/Entropy/Planar/Split/Anchor.lean) 用 Wu 对 Z 的条件投影作双侧乘法。所得投影 Q 属于 k 的代数，同时小于 i、j 两更新。由 [Joint](../../output/UniqueCFT/Entropy/Planar/Split/Joint.lean)，共同固定向量除以 Wu 后只读联合记录，故 E 读数作用于 Q 的像可恢复整个共同角。
* [Row](../../output/UniqueCFT/Entropy/Planar/Split/Row.lean) 与 [Minimal](../../output/UniqueCFT/Entropy/Planar/Split/Minimal.lean) 证明，i 的全部生成元、j 的可数矩阵单位与 Q 生成的代数中，Q 的角为纯标量。[Intermediate](../../output/UniqueCFT/Entropy/Planar/Split/Intermediate.lean) 与 [Factor](../../output/UniqueCFT/Entropy/Planar/Split/Factor.lean) 给强求和为 1 的矩阵单位，借 [TypeI.Reverse](../../output/UniqueCFT/Entropy/TypeI/Reverse.lean) 改从对易一侧描述因子。[Model](../../output/UniqueCFT/Entropy/Planar/Split/Model.lean) 和 [SplitIntermediate](../../output/UniqueCFT/Lattice/Planar/SplitIntermediate.lean) 合并到实格场律。

[ExtensionPath](../../output/UniqueCFT/Entropy/Pulse/Reversal/ExtensionPath.lean) 还给出水平端点在路径反转下不变，以及任意有限路径可继续到水平端点。后续单臂延拓由 rigidity_gap 接入。

## 完整费用

[Extension](../../output/UniqueCFT/Entropy/Pulse/Extension.lean) 的 `Stages.extension hpair hr hg hd hf hc` 给每个词再添单步的完整费用线性界。`hpair : Stages c V s d v`，`hr : (spatialGain Ω).Represents Ω`，`hg : Gluing N R h τ k`，`hd : TubeDuality N s`，`hf : Sweep.ContactBound Ω (planeNet N) R g`。最后的全水平词粗价 `hc` 用 [Short/Linear](../../output/UniqueCFT/Entropy/Pulse/Short/Linear.lean) 的 `b.coarse s he` 即可。已告知 reflection。无需旧稿 growth.md 的分层外扩几何。

* [Segment](../../output/UniqueCFT/Entropy/Pulse/Extension/Segment.lean) 证明两端真实费用有限等价于相对交换子费用有限，正向用已有有限删除，反向只需包含单调。[Finite](../../output/UniqueCFT/Entropy/Pulse/Extension/Finite.lean) 的 `Stages.change_finite` 用相同的两份补全和 `ChangePath.finite` 传递有限性。
* [Padding](../../output/UniqueCFT/Entropy/Pulse/Extension/Padding.lean) 给任意两臂分别补到水平端点，保留左臂作后缀、右臂作前缀。从直扫界推出所有词的完整费用有限。[Replacement](../../output/UniqueCFT/Entropy/Pulse/Extension/Replacement.lean) 随后先得 `Stages.synchronized_of_contact` 及 `Stages.local_of_contact`。两次独立局部替换给 `Path.Local.straight_charge`，由直切读数加三个有号帽费用恢复水平端点词对的完整费用。更强 `Stages.full_le` 对任意长度 n、m 的两词给 16 h |g| n + C(3 + 8n + 8m)。

## 停点

下一声明为 [Deformation](../../output/UniqueCFT/Entropy/Pulse/Deformation.lean) 的 `rejoin` 字段在任意保持两个外臂、两切分盘的中段变形上成立。reflection 正接 SideRoof 到 Stages。此项未写 Lean 文件。候选方案取 T 为变形后的 capped 开域代数，由 capped 对偶 T′ = exterior。取 A = cap (exterior) both。需证两盘落在 A 且 join A both = T。可考虑含两外臂边缘、两盘和新轨道的统一类空图，通过 Propagates 与两切口半圆去缝分成外臂和其余相对交换子。共同图存在性、任意变形对两外臂的保持与代数分割均未证。请同时核对 finite_mixing 的 Geometry.Pulse.Anchor 是否已派给 locality，该项我未写。

此分支全为未提交增量，未改 Comparator。新增的 [TypeI/Local](../../output/UniqueCFT/Entropy/TypeI/Local.lean) 只有酉传输通用引理，尚未接 Model。上述 [Extension](../../output/UniqueCFT/Entropy/Pulse/Extension.lean)、其目录四文件、更新的 ExtensionPath 和 TypeI/Local 已分别严格通过。此前 64 条审计覆盖到 LocalSplit，未覆盖后加的 Extension 系列。最后一次层序检查 4523 文件，发生于 Extension 之前。没有我启动的后台检查。整项目是否有闭合结论以主会话状态为准。

## 2026-12-15 15:48 UTC 本端任务收束

本轮主端已接回各入口。下列路径相对 output/UniqueCFT。所列本人新增或接管的 Lean 文件均分别通过 ./check 的 -DwarningAsError=true 增量检查，未做全库重建、联合公理审计或 Comparator。未提交，缓存与输入保留。本人没有在跑的检查。旧停点中的 Deformation.rejoin 已接通，旧草稿 draft/LawPairing.lean 不参与正式入口。

* 脉冲几何与费用的主入口在 Entropy/Pulse/Variation/{Physical,Finite,Segments,Subdivide,Enclosed}.lean 及 Conformal/Pressure/Variation/{Approach,Passage,Pairing}.lean。含实际的 rejoin、双放法中段、窄片逼近及 Paired，已交 Model/CompletedRows 下游。本人另写 Geometry/Pulse/RailPiece、Entropy/Pulse/Variation/{Middle,Place,Channel,Divide,Contain,Narrow,Interpolate,Remainder}。
* 混合网与环对偶的主入口在 Model/Loop/{MixedBuffer,MixedInset,MixedKelvin,RecordDelete,RecordShrink,AxialBridge,BoundaryInterface}.lean。另有 Model/Loop/{Mixed,MixedJump,MixedMotion,MixedRecord,MixedDelete,MixedClip,AxialPatch,PoleMotion,PoleBridge,BoundaryPatch}、Entropy/Curve/MixedExact、Entropy/Pulse/RemovalQuantum、Lattice/Planar/Mixed/{Net,Support,Tail,Entry,Scalar,Buffer,Action,ScaleSample,Scale,Contract,Puncture,Stage,Partition,DualStage,Clip,Axial,Boundary}、Lattice/Narrow/{RelativeCone,Tilt}、Lattice/Curve/{CommonGeometry,CommonGap,AxialTube,AxialSlide,Inversion,InversionLimit,Straighten,CrossingScale,CrossingAxis,CrossingData,CrossingWall,CrossingEdge,CrossingReading,CrossingSign,CrossingSet,StraightSeparator,CrossingSeparator,RelativeData,AxialComparison,BoundaryPoint}。原 Lattice/Planar/Mixed/{Jump,Inset,Kelvin} 已移至 Conformal/Planar/Mixed，并改相应直接导入（含 Model/Loop/MarkedJump）。滚动几何在 Lattice/Roll/BentDisk 与 Model/Loop/{BentDisk,BentContact}。修补八段在 Entropy/Repair/Join/Right。
* 弧上的散度入口在 Lattice/Report/Arc/{RapidPrimitive,Symmetric,TransportDensity}，上游同目录 {Divergence,Path,Envelope,Primitive,Assemble,Parity,SiteTail,ReadBounds,RapidPath,OrderedPath}。有限代数入口在同目录 {Wide/Taylor,TaylorScore,TaylorDot,ReportDot,CoordinateEquation,EntryJacobian,EntryPairing}，上游 {TaylorTerm,TaylorStep,TaylorProduct,TaylorLinear,TaylorRing,TaylorExp,TaylorSlot,TaylorProject,TaylorLeibniz,TaylorWord,CoordinateTensor,CoordinateMap,CoordinateBasis}。TaylorLeibniz 是已恢复的标量版，向量版由他端另存。
* 内球主入口 Model/Report/Null/InnerExtract 的 LevelFamily.inner_extract 已压到能量三的完整标记，交 ding 做 ArcInterior。依赖本人 Lattice/Report/Profile/Many、Analysis/Rigidity/Profile/{ManyContinuous,ManyCoupling,FixedSlot}、Lattice/Report/Arc/Far/{UniformRead,UniformRemainder,InteriorSite,InteriorRate,InteriorLimit,InteriorSlot,InteriorPower,InteriorHigh,InteriorMode}、Model/Report/Null/{FarUniform,InteriorExpansion,InteriorLevels,InteriorSeries,InnerDiscard}、Analysis/Rigidity/Ward/{SlotGrowth,SlotDiscard}。InteriorSeries 已强制 insert 3。
* 高维收缩旧路线的本人文件在 Analysis/Rigidity/Velocity/{FiberCost,FiberLift,CircuitCurrent,CircuitLogCost,CircuitLogSample,CircuitLogPacket,CircuitLogSpeed,CircuitSpanSpeed,CircuitChargeCurrent,CircuitSignedSpeed}。Circuit.Sparse.current 可接 compress。LogCurrent、SpanCurrent、ChargeCurrent 和 SignedCurrent 的 speed 是带成本条件的充分判据，未由本人證得该统一成本。
* 当前新路线入口 Analysis/Rigidity/Chain/PairSmall 的 Chain.pair_small hf hz hg hs，β、η 独立于 D。上游本人 PairPower、hankel 的 PairGradient。连续 G 与 G Df 的相对反对称差已足够，不需平坦或正定。端点费用由 inversion 的 TariffEnd 承接。主端负责后续整合及核验。
