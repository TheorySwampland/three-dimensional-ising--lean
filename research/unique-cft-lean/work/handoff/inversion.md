# inversion 接力

2026-12-15 12:03 UTC，主端依据该组末次回报补录。角色已结束，无在跑的检查，未提交。

* 最近入口 [Model.Loop.Endpoint](../../output/UniqueCFT/Model/Loop/Endpoint.lean)。`AngularInput.quiet_saturation` 在一个扩展斜率下界下给实际单位盘斜率和饱和。`quiet_restored` 加 `PolygonLoss` 恢复有限和半无限臂。三个 retained 版本分别允许单行、`HasRows`、`NetSaturation`，均沿原序列。
* [Lattice.Loop.RetainedQuiet](../../output/UniqueCFT/Lattice/Loop/RetainedQuiet.lean) 从未平移的窗口试探、输运和下界消去新序列要求。[WingLimit](../../output/UniqueCFT/Lattice/Loop/WingLimit.lean) 和 `Selection.Loop.RadiusLimit` 已接原稿 (85)。[Endpoint](../../output/UniqueCFT/Lattice/Loop/Endpoint.lean) 给双半径比较。`Model.WindowLower` 与 `Model.Reading` 供实际接触和条带。
* 下一步由真实局部换图、内部修补、全段 collar 得 `ShapeBudget`，将 `ArmBudget` 和固定角原环转移接 `AngularInput.plane_budget`、`AngularProbe.plane_comparison`。与 excursion、euclidean 和 sweep 核对共同角度、`PolygonLoss` 和保留系数。一般 collar 右导数命题不能调用。
* 核验命令为 `./check ../draft/InversionTorqueCheck.lean -DwarningAsError=true`，角色末次回报覆盖 205 项声明、分层扫描 4,768 个文件。末轮对 `Model/Loop/Endpoint.lean` 和 `Lattice/Loop/RetainedQuiet.lean` 有更新，未做全量 Lake 合流。

## 2026-12-15 15:51 UTC 本轮状态

本轮从原端的斜率饱和继续。以下均为未提交的增量，保留源与缓存。这里只记本人及两处协同改动，最终以主端清单为准。核验用 `output/./check UniqueCFT/...lean -DwarningAsError=true`。15:51 复核下列 121 个源文件各有时间戳新于该源的 olean。这个检查不比较传递依赖的全部时间戳，不代替联合 Lake 构建、最终公理审计或 Comparator。

### 原格环端值

- `Model/Loop/PhysicalRoll.lean` 的 `FixedArmLimit.physical_collar` 与 `physical_rolls` 把实物二角翼与平面变换接入公共饱和列。`Model/Loop/Across.lean` 的 `unit_across` 与 `GuardTransfer` 给短环、双护弧的原格条件量传递。`GNS.countable_state` 用有限状态及可数备选盖将双翼各切口的混合对偶同时在余可数参数取到。`Model/Loop/Splice/Inward/VerticalBridge.lean` 的 `Track.regular_tight` 给内翻第二轮双站口，gaussian 接其下游。`Model/Loop/Comparison.lean` 供主端接上真实端值。
- 增量路径由 `output/UniqueCFT` 起算，均为 .lean。
  - `Geometry/LoopRoll`、`Lattice/Loop/{ArmBudget,Roll,GuardCurve}`、`Entropy/Contact/Fractional`
  - `Geometry/Collar/{Chart,Disk,Window,Band,Partition,Open,Flip,Thin,Relative,Axis,Radius,Station,Across}`
  - `Entropy/Collar/{Arm,Wing,Charge,Flip,Exterior,Dual,Area,Radial}`、`Conformal/Collar/Reserve`
  - `Lattice/Collar/{Fill,Cut,Retain,Group,Region,Outer,Channel,Stage,Expand,Side,Grow}` 与 `Lattice/Curve/{ArmCover,GuardCover,State}`
  - `Model/Loop/{Fixed,Bound,Comparison,Collar,Guard,GuardExact,ChannelJump,Channel,Annular,ChannelScale,ChannelUnion,GuardChannel,GuardOpening,StateRegion,StateMark,StateJump,ProbeContact,Radial,RadialCut,Across,GuardTransfer,PhysicalRoll}`
  - `Lattice/Loop/Splice/Inward/{Apron,Chamber,ChamberShrink,VerticalGrowth,VerticalSpace,VerticalMotion,VerticalBoundary,VerticalRegions}`、`Model/Loop/Splice/Inward/{VerticalTrial,VerticalBridge}`
  - 与 gaussian、euclidean 协同调整过 `Model/Loop/Arm` 的掩码子列和 `Lattice/Collar/Envelope` 的覆盖半径。`Fill` 曾置于 Entropy/Collar，正式使用 Lattice/Collar。未清理旧缓存。
- `draft/InversionPhysicalCheck.lean` 曾局部查询 15 条声明，结果只依赖 propext、Classical.choice、Quot.sound。当时 17,253 个导入，未见题面或 Reference 导入。此后 law 调整过 Planar/Mixed 层路径，旧局部查询的时间范围截止于迁移前。

### 解析弧与实际标记

- `Analysis/Rigidity/Arc/{FiniteNormalization,BranchResidue,LocalBranch,Normalization,Normalize,CurveBranch}`。由 finite_mixing 的商维数有限性和 conformal_gap 的一维曲线商给正规化 Noether 性、离散赋值环局部分支与剩余域匹配，入口 `curve_branch`。
- `Analysis/Rigidity/Arc/{Bound,Bilinear,Relative,RealMatrix,RealSlice,Pullback,Realization,Coordinate,Series,Analytic,QuotientTest,Transport}`。由整相关给复数胚界，取实部并折回原有限维空间，接实物 Artin、Taylor、realize 和全部有限阶读取。
- `Lattice/Report/Arc/{EntryTransport,EntryCriterion,JetTriangle}`、`Lattice/Report/Profile/WardFor`、`Model/Report/Projection/MarkCenter`、`Model/Report/Null/{LevelResidue,LevelPairing,BalancePairing}`。有限环用 (LJ)ᵀH(Li) 配对，其中 H 取双线性对称化，逐 jet 使用已传回的 HB 平衡。切环下降两步合成并处理生成元阶数。
- `Model/Report/Spatial/{Marked,ArcBalance,ArcPairing,ArcOrder,ArcMany,ArcKernelProject,ArcExtend,ArcTriangle,ArcRise,ArcInduction,ActualBalance}`。对所有有限点数同步归纳 `WardFor`，将 variation 的 `ArcAscent` 与 conformal_gap 的基点、互易接口相接。15:26 UTC `L.arc_balance hμ hcf hL hr hu` 严过，其中 hu 为同一实图表的 PosteriorUnique，无额外正半径。已交主端与 landing。`draft/InversionArcArg.lean` 是检查展开参数的本地命令，严过。`draft/InversionTangentInclude.lean` 是早期重叠尝试，转入 draft 后未复检，正式证明使用 undertaking 的 `Model/Report/Spatial/Taylor`。

### 解析运动

- `Analysis/Rigidity/Velocity/{CircuitSegmentBill,CircuitSegmentChain,CircuitWindow,CircuitWindowBill,CircuitWindowChain,CircuitWindowAverage,CircuitWindowSpeed}`。单段原电流费用、任意链重拼、固定半径的贪心窗口、混合包和 `WindowLaw.mild` 均严过。此路线需要额外的统一锚点短段输入，已让位于主端采用的 Grove 与 Tariff 方案。
- `Analysis/Rigidity/Chain/{TariffEnd,TariffDecrease}` 已严过。对数斜率至少 8 时，`end_value` 导出残差范数单向导数，`end_cost` 给严格端费。由实物 `Directions`、局部一形式导数和两端正残差得 `Tariff.decrease hβ he hk hM hpay hf hh hU`。此处 hpay 取 `K*(4+(K+1)*1) ≤ ε*M/16`。主端在 `Chain/TariffLocal` 接合。
- 后续请以主端在 `Model/UniqueLimit` 与 `Comparator/Unique`的实际声明、联合清单、验证命令记录为准。若出现旧 olean 路径问题，先核查 Planar/Mixed 的新导入以及 `Lattice/Collar/Fill`。不要从旧稿反向替换当前文件。

15:52 UTC 复核上述 121 源的直接导入，未见反向层、缺失本地模块、Challenge 或 Reference。未运行联合审计。已见主端 `Model/UniqueLimit`、`Comparator/Unique` 的本地 olean，后者原命题四行与 `input/Challenge.lean` 19–22 一致。正式合流、最终公理与 Comparator 结果仍以主端记录为准。本人所有检查已回收，未留运行中命令。
