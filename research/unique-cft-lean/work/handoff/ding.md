# 外场、磁投影与有限角缝

2026-12-15 12:02 UTC。正式代码均在 [UniqueCFT](../../output/UniqueCFT/) 下，与主目录 [ENTRY](../../ENTRY.md) 使用相同构建环境。下述已经通过的局部定理没有完成整个唯一性命题。当前不提交。

## 有限格图与局部观测

* [ExternalField](../../output/UniqueCFT/Lattice/ExternalField/) 使用上游已证 DSS 逐点影响及任意实场协方差界，经有限图分配函数四项差和无限钉扎得到极端赔率比较。配合 finite_mixing 的任意配置比较，给出任意其余模式下的局部事件乘积上界与下界。多带乘积控制使用 [OddsComposition](../../output/UniqueCFT/Analysis/OddsComposition.lean) 等的核复合估计。
* [Partition](../../output/UniqueCFT/Lattice/ExternalField/Partition.lean) 的 `Mixing.abs_log_part_le_bandCost`、[Window](../../output/UniqueCFT/Lattice/ExternalField/Window.lean) 的 `Mixing.exists_window_band_decay` 给内外分配函数差和错配输入的任意幂屏蔽。保留剂量、范围及正交性等前提。[StageBoundGrid](../../output/UniqueCFT/Conformal/Deformation/StageBoundGrid.lean) 对真实格点轮廓给出 64 格宽内的剂量界与全域规则性。整体见 [OBSERVATION](../OBSERVATION.md)。
* [Field/Coupling](../../output/UniqueCFT/Field/Coupling/) 的 Dense 系列证明局部 L² 柱函数稠密与全域紧支测试生成。结合 [Reserve](../../output/UniqueCFT/Lattice/Reserve/) 和 compact_orbit 的非平凡磁迹，`Coupling.exists_reserve` 对任意有内部的更新域给有限多互斥、给定任意非零外部事件后仍为正概率的局部事件。`Coupling.lpMeas_localGerm_union_of_separated` 合并正距有界平面部分。
* [Fusion](../../output/UniqueCFT/Lattice/Fusion/Proof.lean) 的 `Fusion.pairApproximation ν` 用双鬼点与多中壳的成对探测，证明正测试双曲正弦读数的秩一近似。补证见 [ding-fusion.md](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261215-unique-cft/work/ding-fusion.md)。和 Signed、SignedPivot 接合得 [Mixing.signedDeterminant ν](../../output/UniqueCFT/Lattice/Signed/Proof.lean)，无附加模型假设。原稿的更强稀有分母四端偶余项没有在此证明。

## 比较词

[Comparison.Proof](../../output/UniqueCFT/Lattice/Strip/Window/Comparison/Proof.lean) 的 `Comparison.of_stages r hu hv hd hvol hV ha hx` 已通过。由两个实限制代数的张量双交换子，经统一强星近似、单份矩阵恢复、harmonic 的乘积逼近、复化与 Gram 截断，得到局部 `ComparisonWords`。`ha` 由 ssa 的 `Density.approximation` 给出，`hx` 由 plane_entropy 的 `Germ.exterior_centralizer` 给出。下游交 ssa。

## 角缝

* [Modular/Sector/Hair](../../output/UniqueCFT/Conformal/Modular/Sector/Hair.lean) 的 `hair_core`、`hair_strong` 已通过，但需正二次剖面对偶 `(G.net.cut (quad d)).commutant ≤ G.net.alg (opposite (quad d))`。既有 `CutData.dual` 只覆盖次二次增长。直接引用不能消掉这个前提。
* 标量路线避开上述前提。[Level/Pack](../../output/UniqueCFT/Geometry/Sector/Level/Pack.lean) 由外向分离变化的可加性、固定上下端的反单调性和平移一致连续，平移复制单个窄缝，得到一致小代价。[Notch](../../output/UniqueCFT/Geometry/Sector/Level/Notch.lean) 用连续折线压住有限多个缝。[Level.fill](../../output/UniqueCFT/Geometry/Sector/Level/Fill.lean) 已通过，允许上半连续的实际轮廓。
* [Conformal.Sector.Fill](../../output/UniqueCFT/Conformal/Sector/Fill.lean) 的 `UniqueCFT.Modular.Sector.outward_cost hμ hR hc hd hl hu`、`fill_reading hμ hR hc hd hl hu Z hcd hB he hF` 已严格通过。用 gaussian 的 `outward_add` 及 geometry_gap 的 `reading_uniform`，后者用 [cone_shift](../../output/UniqueCFT/Conformal/Modular/Sector/Shift.lean) 和固定两端谱支配。已交 geometry_gap 组装 Laws。

## 局部代价

[Opening.Result](../../output/UniqueCFT/Conformal/Pressure/Opening/Result.lean) 的 `UniqueCFT.Entropy.Pressure.Budget.added K D v hl ht hh hp hg hf h₀ h₁` 已严格增量通过。用 [Thin](../../output/UniqueCFT/Conformal/Pressure/Thin.lean) 的 `SeparatedTilt.tendsto_reflected`，对 `Short.Remote` 和 `Short.Small` 作混合半平面图，正半面保持原样，负半面用 tilt。缝用 `TiltMotion.remove`，比较用 `MixedCut G` 在 −f 代两次 f。

下一条为 conformal_gap 组装 `UpperRectangle`。参数 `K : Kinematics G`、`D : CutData K.system`、`v : Vacuum G.vacuum`、`hl : Sweep.PlanarLocal (planeNet G.net)`、`ht : ThinControl G.vacuum (planeNet G.net)`、`hh : HorizontalRemoval G.net`、`hp : Propagates G.net`、`hg : Remote w g`、`hf : Small w f`。待合流的 h₀ 与 h₁ 分别为 `join Q (G.net.alg (rest w)) = G.net.cut 0` 和 `join P (G.net.alg (rest w)) = G.net.cut f`，此处 Q、P 取对应 cap。由 `obtain ⟨left,right,mirror,added,negligible⟩ := Budget.added K D v hl ht hh hp hg hf h₀ h₁` 直接填最后两字段。局部比较还需真实大背景的 before、after、test、apart 与 capture 等前提。已告知 conformal_gap。

## 未合并范围

上列全部文件仍在共享工作树，未自行 git add 或提交。最后一轮新增 `Geometry/Pulse/Short/{Hinge,Reach}.lean`、`Conformal/Pressure/Opening/{Cover,Cell,Pair,Result}.lean`、`Conformal/Sector/Fill.lean` 均已逐份严检，但没有列入下述旧公理审计。续接时可在审计草稿中扩充七个模块，更新模块计数。当前无运行中的自有 Lean 任务。

## 重现

在 [output](../../output/) 按单文件串行执行，增量依赖由各写者先行生成。以下审计覆盖所列局部分支共 242 个模块中 1063 条公开定理，扫描 15336 个导入名，无题面导入，仅有三项标准公理。图层检查在 4540 个文件通过。全仓验证由主会话安排。

```sh
./check UniqueCFT/Lattice/Strip/Window/Comparison/Proof.lean -DwarningAsError=true
./check UniqueCFT/Conformal/Modular/Sector/Hair.lean -DwarningAsError=true
./check UniqueCFT/Geometry/Sector/Level/Fill.lean -DwarningAsError=true
./check UniqueCFT/Conformal/Sector/Fill.lean -DwarningAsError=true
./check UniqueCFT/Conformal/Pressure/Opening/Result.lean -DwarningAsError=true
./check ../draft/ExternalFieldAudit.lean -DwarningAsError=true
./layer
```

## 2026-12-15 15:49 UTC 续接记录

本次主端已收回分工。下列均在共享工作树 `output/UniqueCFT` 原位，未自行合并或提交，逐文件执行 `./check UniqueCFT/...lean -DwarningAsError=true` 通过。各组继续修改的文件要按当前磁盘复核。本次未跑全库、公理审计或 Comparator，以上旧审计范围不覆盖本轮。本人没有遗留编译进程。

* `Conformal/Pressure/Budget/{Reserve,Rectangle}.lean` 补两条真实 join 和 `Budget.upper_rectangle`，后由 harmonic 推广 `*_of_range`。另有 `Entropy/Pulse/{ArmEdge,ArmLateral,ArmBorder,ArmBody}.lean`、`Geometry/Pulse/RailPieceCompact.lean`、`Conformal/Pressure/AlignedMatched.lean`、`Entropy/TypeI/Outer.lean`、`Entropy/Pulse/Short/Outer.lean`、`Conformal/Pressure/{AffineReverse,Variation/ChartJoin}.lean`，无界仿射补集 `Aperture.affine_reverse` 和四条图表识别已交付。
* `Entropy/Loop/Fillet/{Mass,Radius}.lean`、`Entropy/Loop/Corner/{Graph,GraphTie,GraphSupport,GraphMotion,PivotHeight,PivotMotion,PivotFit}.lean`、`Entropy/Loop/Turn/{Projection,Jacobian,Horizontal}.lean` 给半径分解、孤立角对称旋转、角向速度与横向换元。
* `Lattice/Report/Gauge/{Isolation,Forecast,Fine,LetterBound,Trial,TrialLimit}.lean`、`Lattice/Report/Lift/{Derivative,Legal,Bound,Components,Tangent}.lean`、`Lattice/Strip/Window/Mixed/{Multiplier,Exterior}.lean` 给统一任意边界隔离、条件试验极限、真实 `responseDirection` 乘积导数和外部乘子强逼近。
* `Lattice/Report/Null/{Ring,Marker,Readout,Mark,Coordinate,Scalar,Extension,Continuous,Binomial,Power,Orthogonal,Normalize,Symmetry,QuotientParity,Parity,TableParity,StationaryRead,LowRead,VacuumRead,StationaryLaw,MarkerResidue,Lower,SectionSymmetry}.lean` 给有限环 `System.marker`、`Regular.normalized`、`Marker.equivariant_mod`、`Marker.equivariant_M_mod`、`System.lower` 与 `Marker.lower`。可用非满射代数投影。
* `Model/Report/Null/{Covariance,LevelParity,LevelGap,LevelLower,PosteriorParity,Vacuum,LowMode,ReadGauge,ReadContinuous,VacuumUnit,VacuumShift,StationaryLaw,PosteriorLaw,MeanResidue,ReadIntegral,FamilyLower,PairAverageSub,InnerResonant}.lean`、`Lattice/Report/Arc/{StationaryRows,CenterCell,MeanProject}.lean` 给真实双场 `covariance_bound`、`low_even` 与 `low_odd`、读数连续与不可见空间闭、`Null.posterior_stationary`、基点期望、`LevelFamily.lower`、`pairAverage_sub` 和共振层筛选。
* `Lattice/Report/Spatial/{Motion,Action,Update,Fixed,Coordinate,Loss,Sensor,Smooth,Menu,Bit,Selector,Table,CubeAverage}.lean`、`Model/Report/Spatial/{Probe,Stable,Physical,Spectral,Transport,Section}.lean` 给 `Spatial.Cube.spectral` 与协议等变。去掉反向依赖后连带复检 profiles 的 Bump、Cube。
* `Lattice/Report/Profile/{Residue,ManyLimit,ManyScheme}.lean`、`Model/Report/Profile/{Residue,ManyResidue}.lean`、`Analysis/Rigidity/Ward/InnerOffset.lean`、`Model/Report/Spatial/{ArcSlot,ArcProjectedInterior,ArcInnerFrame,ArcInterior}.lean` 给 `Profile.PairLimit.residue`、`Profile.ManyLimit.map`、`.of_scheme`、`.residue`、`L.arc_interior`。sweep 已接 ArcProjectedSplit，variation 接 ArcAscent。
* `Analysis/Rigidity/Velocity/{CircuitGapCost,CircuitGapError,CircuitSampleFull,CircuitSample,CircuitScalar,CircuitScalarThreshold,CircuitScalarCuts,CircuitLocalWork,CircuitAverage}.lean` 给带权 gap 费用、双向可比性、单调投影到阈值以及 `average_balance` 精确方差。备用路线仍缺任意长路径上逐包保持弱前缀非负的统一稀疏分解，不能仅从全矩阵 PSD 直接推出。
* 主端改走 Project 路线。最新交付 `Analysis/Rigidity/Chain/TariffArithmetic.lean` 的 `Tariff.fee_bound hβ he hM hv hd ha hb`，conformal_gap 已用在 `fee_derivative`。下一步由主端和对应组继续合流 `Tariff.Decrease`、`WeakPrinciple` 到实际 `Model/PlaneRigidity`，再做整个原命题的编译与公理、Comparator 核验。本分工未声称原题闭合。
