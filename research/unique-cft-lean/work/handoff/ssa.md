# 平面熵与正距窗比较

2026-12-15 12:02 UTC。以下入口相对 `output/UniqueCFT/`。单文件均在 `output/` 内用 `./check 文件.lean -DwarningAsError=true` 增量核验。统一 Lake 重建和 Comparator 由主会话负责。

## 物理窗

* [Window.Reading](../../output/UniqueCFT/Lattice/Strip/Window/Reading.lean) 给只由场律决定的 `physicalReading`，`physical_rectangles (ν := ν) hμ` 可填入 `Model.Strip` 的 `ReadsRectangles`，`physical_rate hμ hr hw` 与 `physical_square hμ hw` 给同一数值的移动宽度极限和连续正方形极限。[审计](../../draft/SSA/Actual.lean) 的九个顶层声明仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

* [Window.Actual](../../output/UniqueCFT/Lattice/Strip/Window/Actual.lean) 的 `StripWindow.localization_of_limit (ν := ν) D hμ` 已从题面次列极限与任一 `D : Entropy.Planar.Records μ` 给出 `PatchLocalization`。`physical_trials D hμ hK ha` 给全角度矩形的内外试探。`D` 可直接取 `Planar.canonical (ν := ν) hμ`。取极限的次列、有限观测体积、两块略大区域均可变化，`Records.unique_of_limit` 保证物理代数一致。下游见 `Model.WindowTrial`。
* [Window.Localization](../../output/UniqueCFT/Lattice/Strip/Window/Localization.lean) 合并 `Dual` 的双中央化子、`Comparison.Proof` 的实张量比较词和 `Keep.Trial` 的原始测试限制。`Keep.Exterior` 按同一有限体积的图表置换实现放大，避免比较词跨越缓冲记录。实际积分见 `Window.Density.Approximation`。
* [Window.Density](../../output/UniqueCFT/Lattice/Strip/Window/Density/Approximation.lean) 的 `Density.approximation r i j hd hvol hV` 对任意穷尽、闭包分离的带缓冲双窗给出所有正误差的 `Kosaki.DensityApproximation`。`Factor` 拆出联合环核、左核与遮去左核心的右核。`Physical` 给整列收敛及逆平方上界。`Triple`、`Expansion` 以左右与外部三块记录的有限交事件作均方逼近。`Moment`、`Prediction`、`Independent`、`Gram` 把条件均值从原始联合律带到独立双份空间。
* [Window.Single](../../output/UniqueCFT/Lattice/Strip/Window/Single/Strong.lean) 的 `strong_closure` 从任意有限向量强星逼近取逐格范数至多 `‖x‖ + 1` 的恢复矩阵。`Single.Complex` 识别真实更新，`Single.Pairing`、`Reflected`、`Weak`、`LocalWeak` 给磁代理的矩阵配对、反射误差和远区共同弱代表。原格条件概率的交叉比、剔带、强极限和固定版本依次见 `Window.Likelihood`、`BandVariation`、`Whole`、`Canonical`。
* 基础矩阵与格点入口包括 `Entropy.SSA`、`Entropy.Mutual`、`Entropy.Pinned`、`Entropy.MatrixDense`、`Lattice.Pinned.Strip`、`Lattice.Pinned.Disk`。正距传递仍以实际次列极限为起点，它本身不证明全格距唯一性。

## 平直费用

* [Conformal.Pressure.Line](../../output/UniqueCFT/Conformal/Pressure/Line.lean) 的 `Entropy.Pulse.Short.line K hμ D e he hN s v hR` 按实际物理平面单盘识别得到 `Line s v (bandRate ... (2*R))`。[审计](../../draft/SSA/Line.lean) 的主声明与三个矩形辅助声明均只依赖标准三公理。
* [Short.Lower](../../output/UniqueCFT/Entropy/Pulse/Short/Lower.lean) 用固定深度、长度 L 减两端常数的长矩形测试平直边。对位移后的对楔作一次固定 boost，保留外部端距并放大法向间隙 d，由 [PressureExterior](../../output/UniqueCFT/Lattice/PressureExterior.lean) 得剩余互信息 ≤ C(1+L/d)。选 d 足够大，再让 L 趋于无穷。这个证明直接处理 `shortside.md` 第五节后续需要的下盖，不依赖 `linecost.md` 里微分识别的额外结论。
* [Short.Series](../../output/UniqueCFT/Entropy/Pulse/Short/Series.lean) 和 [Short.Sum](../../output/UniqueCFT/Entropy/Pulse/Short/Sum.lean) 从双向二幂费用可和推出两项误差收敛。另补 `Entropy.Inner.Rectangle.Average`、`Shrink` 和 `Lattice.Inner.Rectangle.Small` 供内侧比较。

* [Model.Line](../../output/UniqueCFT/Model/Line.lean) 的 `GNS.completed_line hμ hR s v hr` 把上述平直下盖接到 OS 重建网，数值为 `bandRate (vacuum R) (completedGround hμ hR).net (2*r)`。已交 `Model.Rows` 合流。
* [Short.Period](../../output/UniqueCFT/Entropy/Pulse/Short/Period.lean) 的 `Budget.short_words b hR ht ht' hk B` 对所有端点长度不超过 B 的平直词给同一 o(h) 误差，`Budget.period b hR ht ht' hk` 取四步周期。两端选择满足 τh/2 ≤ ρ ≤ τh 的二幂宽度，轨迹的偏离由时长平方控制。对原轨和平轨的公共下轨应用两次 `Budget.bound`，再用小尺度可和性取实步长趋零。此处前件仍为 `Budget`，物理预算由其他模块供给。[审计](../../draft/SSA/Pulse.lean) 的六条声明仅依赖标准三公理。

## 暂停交接

* 本分支已无待编译声明，无后台任务，所有改动保留在共享工作区，未提交。下一声明由 reflection 在 `Model.Rows` 下游将 `GNS.completed_line`、`Budget.period`、实际预算与其他短切估计合成 `SharedRows`，其中 `RowScale.data` 仍需 `Tile.Tested`、普通和标记价格与 `Path.Short`。variation 使用 `Budget.short_words`。本分支没有证明这些联合前件或唯一性终点。
* 未合并入口为上文的 `Model.Line`、`Conformal.Pressure.Line`、`Lattice.PressureLine`、`Entropy.Pulse.Short.{Detector,Straight,Frame,Lower,Series,Sum,PeriodCost,PeriodScale,PeriodSigned,PeriodProfile,Period}`，以及物理窗、矩阵、钉扎、矩形相关文件。统一模块导入、Lake、Comparator 均留主会话处理。请保留审计文件 `draft/SSA/{Actual,Line,Pulse}.lean`。
* 修复了 `Short.Rate` 重名。coulomb 恢复原稿至 `Short.LongStrip`，当前 `Short.Rate` 归 harmonic。随后 Lacia 依次对 `Lattice.Strip.Lower.Long`、`Entropy.Pulse.Short.Lower`、`Lattice.PressureLine`、`Conformal.Pressure.Line`、`Model.Line`、`draft/SSA/Pulse.lean` 重跑严格检查均通过。六个公理审计结果仍为标准三项。此前 `./layer` 核验了当时 4754 个模块，分离同名文件后未重新全量核验。


## 本轮增量核验

本轮覆盖 147 个分文件，路径相对 `output/UniqueCFT/`，下文省略 `.lean` 后缀。均用 `output/check` 加 `-DwarningAsError=true` 逐文件增量核验，未改公共总入口、题面或其它单元，未提交。2026-12-15 15:49 UTC 已按清单检查对应增量对象存在且均未早于源码。此检查不涵盖后续依赖变化、全量 Lake 构建或最终公理、内核与 Comparator 核验，统一结果以主端工作记录为准。所有分支保留原位，含未并入总图的路线。

* 真实短周期与轨道。 `Geometry/Pulse/RemoteRail`、`Conformal/Pressure/RemoteRoom`、`Entropy/Isolated/LatticeFinite`、`Model/FiniteArm/Short` 给远窗、正长直臂、统一短词费用。`Entropy/Pulse/{RampShelter,RampBelow}`、`Conformal/Pressure/{AlignedBelow,AlignLower}`、`Entropy/Pulse/Variation/{Truncate,Clip,Restore}`、`Conformal/Pressure/Opening/Probe`、`Geometry/Pulse/{LayerNarrow,LayerPeak,LayerRefine,LayerApprox}`、`Entropy/Pulse/Variation/{Backdrop,Rise}` 给不超过目标的逼近、单层微段分解和真实物理窗口。 `Layer.Single.approximate` 可预给任意正宽度上限和相对空白比。
* 局部角与旋转。 `Entropy/Loop/Corner/{Rigid,Half,Integrable,Sharp,Lower,LowerBound,FlatFront,RightAngle,Foot,Mass,Pair,PivotTie}`、`Entropy/Loop/Turn/{Vertex,Support,Arm,Joint,Panel}` 给原始 rootCost 与互余角换元、半盘控制、直角积分、`oneForce_of_pair`、转动支撑及 `Turn.sandwiched`。
* 混合代数的补缝与对偶。 `Model/Loop/{MixedJoin,MixedPatch,MixedSeries,MixedFee,ExactUnion,LocalBridge,MixedMovement,AxialDual,RegularRadius,Interface,MarkedJump}`，`Lattice/Narrow/{Projection,DistanceCone,Distance,Inward,ConeShift}`、`Lattice/Planar/Mixed/{Distance,Neighborhood,Smooth,Cutoff,Cover,ConeMovement,Fresh,AxialComparison,AxialCover,Nearest,Quadratic}`、`Geometry/Kelvin/{BallAt,SmallShift,BallEstimate,NormalShift,Level,LevelBall}`、`Lattice/Curve/{Piecewise,RollingCone,RegularScale,Implicit}`，给同步标记的可数例外、局部扩张和混合交换子精确性。`h.mixed_with_special`、`h.mixed_interface` 对接 law 的轴向小窗几何与边界半平面。`MixedFee` 的原同名声明已改为 `mixed_promote_patch`。`MarkedJump` 的 import 由 law 随 Jump 一并迁移。
* 实际拼合入口。 `Lattice/Loop/ContactFlex{,Keep,Valid,Region}`、`Geometry/Collar/{Large,LargeHull}`、`Lattice/Collar/Large`、`Model/Loop/{Large,SubLarge,AnnularWindow}`、`Lattice/Loop/Splice/Inward/{VerticalInset,VerticalCollar}`、`Model/Loop/Splice/Inward/{VerticalStation,VerticalDual,VerticalOpening}` 接大帽到任意盘外双翼、活动环截面、内凹第二轮 GateOpening。
* 位置积分校准。 `Analysis/Quadrature/Residue{Cauchy,Shell,Bound,}` 的 `Quadrature.residue_limit` 给任意实半径大于等于二的格积分差常数与 O(r⁻¹ᐟ²)。`Analysis/Rigidity/Ward/{AnnulusSupport,Annulus,AnnulusFlux,Calibration,Replacement,CalibratedSum,RadialBoundary,RegulatedFlux,RadialRate,ShellTest,ShellOrder,ShellEstimate,ShellExpansion,ShellAverage,ShellLimit}` 给环带积分、导数、校准余项、奇消去、有限阶差分和统一几何尾。`Channels.shell_*` 由 variation 另接。
* 后验核与实际标记。 `Lattice/Report/Arc/Far/{Remainder,Pure}` 的 Remainder 经 geometry_gap 许可抽取 `pair_remainder_fixed` 并保留原签名。`Analysis/Rigidity/Profile/{RadialHigh,PowerStencil,PowerRefine,PowerDescent,RadialUpgrade,GapUpgrade,RemoteGap,RemoteStencil}` 给任意高阶差分与伸缩漂移推出固定多项式指数下所有混合差分、远端插值，核心为提升间隙权抵消细化公式中的阶数因子。`Lattice/Report/Profile/NearSample` 给碰撞附近实际采样。`Model/Report/Profile/{Shift,Result,ManyResult,LevelPower,Higher,Frame,FrameTransfer,Levels,Ward,SlotTable,FreeSlot,SlotChannel,SlotProjection,SlotSeries,SlotExpansion}` 将 LevelFamily 与实际 StationaryLaw 接入两点和多点核、`critical_ward_projected` 的主项严格衰减及 `slot_expansion G M hq hp ho hspin hg hℓ i m` 的任意阶短距余项。FixedSlot、SlotRadius 由 hankel 验，SlotFix、SlotRead 由 locality 验。
* 任意链。 `Analysis/Rigidity/Velocity/{Lipschitz,Transport,TransportCost,TransportBasis,CircuitMatch,CircuitMovePair,CircuitPair,CircuitSegment,CircuitCentered,CircuitSegmentMoment,PathPacket,PathAnalytic,GroveRoot,GroveVectorTransfer}`。有序正负配对在每道切口具有精确费用，`Circuit.pair` 处理同位置任意重数，接入维数递归的稀疏分解。三条 `TransportBasis` 中的主式名为 `transport_basis_action`，避免与 central 重名。`segment_moment E` 给任意分段局部尺度的补偿，`Path.analytic` 给全链 Lipschitz 选择。主路线经 `root_dist`、`vector_transfer` 对接 Grove 终端速度，再由 `Analysis/Rigidity/Chain/TariffExpense` 的 `Decrease.expense_deriv` 给链边费用的导数和。单独的无符号 Lipschitz 界不足以控制伸缩方向，主路线用带权的速度和变分补足。

2026-12-15 15:53 UTC。主端通知主定理闭合并转入复核，Lacia 已结束本组 Lean 工作，无遗留进程。最后只读核对 `Model/UniqueLimit` 和 `Comparator/Unique` 均已有增量对象，后者声明与 `input/Challenge.lean` 一致。主端负责最终公理和 Comparator 的正式判定。本组无待补 Lean 子项。若后续验证报错，应优先定位实际导入链中对应的独立模块，沿用原增量缓存分文件复检，避免并发整库重编。

