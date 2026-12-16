# Two-point normalization, local estimates and modular integral

Checked on 2026-12-15. Paths below are relative to `output/UniqueCFT/`. The results are independent components of the proof of `exists_unique_cft_limit`. The field classification and the higher even Ward identities still require their global inputs.

## Field and conformal reduction

* `Field/TwoPoint.lean` proves `exists_unit_two_point_of_similarity` from the subsequential scaling limit, a separated moment kernel and similarity covariance. The positive coefficient comes from the strict fourth cumulant and nonnegativity of mixed moments. All orders use the same positive multiplier.
* `Field/RadialPositive.lean` proves `two_point_pos_of_weak_limit` for nonzero weak limits in arbitrary positive units before scale covariance. The radial and reflection arguments use `Field/RadialBasic.lean`, `Field/RadialBump.lean` and the reflection-positivity module.
* `Field/Parity.lean` gives spin reversal and vanishing odd kernels. `Conformal/LowOrder*.lean` handles orders zero, two and odd. The remaining interfaces are `conformal_iff_higher_even_patch_ward` and `conformal_iff_higher_even_smeared_time_ward`.
* `Field/PlaneRemoval.lean` gives `exists_plane_removal_cost`. For every positive integer N a smooth test with the original support constraint vanishes at distances below 1/(4N) from the plane and has squared error at most C/N. This follows from packing disjoint translates and applying the Griffiths inequality. `Field/PlaneRemovalCylinder.lean` gives the bounded continuous cylinder version and almost sure approximation of single readings.

## Observation grid and plane entropy

* `Observation/Tiling*.lean` partitions each physical cube by half-open cells. The center has `8*N^3` labels, each surrounding layer has `56*N^3`, and the exceptional boundary band costs at most `960*M*N^2`. Use `controlled_gridTable`, `gridEquiv` and `ae_sampleSite_reflect`. The even-site alignment needs `4*N ∣ R`.
* `Entropy/Partition/Average.lean` gives the long-rectangle upper partition with remainder `16*C*n*(1+G/d+L/G)`. The bridge `Sweep.stripPartition_of_domination` in `Lattice/Partition/Plane.lean` takes pointwise eventual domination of each fixed pinned rectangle. `Lattice/Pinned/ShellScalar.lean` supplies geometric bounds for the rectangle construction.
* `Lattice/Narrow/Power.lean` derives the strict half-power gain from the axial and exterior estimates. `Curve.lean` and `Bulk.lean` cover a bounded-variation tube by patches whose odds bounds hold for all finite boxes and backgrounds. `Event.lean` recovers the exponent `(2*α-1)/8` for the fourth-root loss.
* `Lattice/Narrow/Separator.lean` and `Split.lean` handle two separated plane ends. `GermGrid.lean` through `GermSeparation.lean` give a fixed physical square grid, a rectifiable seam, retained records and actual integer shells. `GermPrediction.lean` gives `exists_record_cost`, `pairing_error` and `retained_factor` for the finite product of labels on retained pieces.

## Conditional rectangle

* `Entropy/Inner/Rectangle/Pin/Result.lean` gives `Partition.Law.conditional_cut` with a single `ConditionalCut` hypothesis. It charges two units for the two guard measurements, eight for four bands, two for removing the remote parts and zero for returning the records to the near wings. `conditional_split_sharp` charges one mutual information between the full groups. The rectangle proof uses these results in `Entropy/Inner/Rectangle/Finite.lean`.
* `Pin/Initial.lean` handles an earlier record W through `Law.after`, `Budget.after`, `Law.conditional_forget` and `Law.conditional_cut_pinned`. `Pin/Prior.lean` gives `Law.conditional_split_many` for an arbitrary list of groups and varying information bounds.

## Integral input

* `Analysis/Abel/Inversion.lean` gives the pointwise monotone inversion `invert`. `HalfLine.lean` gives integrable kernel differences and the half-line mass `2/d`.
* `Analysis/Modular/Contour/Integral.lean` gives `integral_pair_shift` for entire functions bounded on the closed strip, and `integral_weight` for the Gaussian. The unique pole is removed with divided differences. `Contour/Window.lean` lifts the scalar identity to `C(Axis, ℂ)` by Bochner integration.
* `Entropy/Cocycle/Weight.lean` takes finite spectral data and a pointwise resolvent compression estimate. Its `weighted_integral` gives the phase bound with coefficient one. `Entropy/Phase/Finite.lean` instantiates it on the four factors. `Cocycle/Closed.lean` identifies the weight as `1/(4*sinh(s/2)^2)` by Euler reflection. `Cocycle/Time.lean` gives `finite_time` in ordinary modular time. Both functions use zero at the single frequency zero, a null set.

## Moving matrix table

* `Conformal/Modular/Table/Exhaustion.lean` turns a cyclic interior matrix reserve for P, approximation of Q and X, P ≤ Q and commutation of Q with X into simultaneous nested finite approximations under the vacuum hypotheses. The lower information is recovered before enlarging the upper matrix. A single diagonal handles the upper and upper joined corners. `Table/Separable.lean` derives separability from the small matrix sequence.
* `Table/Limit.lean` gives `Frame.four` with bound `3*‖A‖+‖E‖` independent of all approximation indices. The spectral choices and the measurable defect are common to all tests. `Table/Ray.lean` constructs the summable subsequence and the limiting ray from `Table.Family`. It takes one ordinary wedge realization and the vacuum data. `Table/Geometric.lean` gives the vertical translation identity from compact plateau families.
* `Table/Complement.lean` supplies `unmodified_complement` for the physical domain, which is the commutant of the joined corner. It turns a local lower bound and translated upper bounds at a right-continuous radius into the strong limit needed in `Family`.

## Ray cut

* `Geometry/RayCut/Orbit.lean` proves that the open union of the limiting moved disks is the square tube. `Schedule.lean` uses only disks at the integer step boundaries and spacelike separation from the two continued tips. A completed square removes the bend from both outer estimates.
* `Conformal/Modular/Table/Tip.lean` and `Continue.lean` prove separation from the infinite trajectories. `Domain.lean` combines the full open arm with its step disks. `Body.lean` recovers its algebra by gluing and applies the exact Weyl motion at the marked step. `Rest.lean`, `Run.lean` and `Long.lean` give the uniform profile bounds directly for the long word.
* `Table/Reserve.lean` uses a single planar development for the flat opposite wedge. Unitary conjugation recovers interior matrix tests for every other required cut. The hypotheses on the real net are separability and `PlanarLocal (planeNet G.net)`. `Jump.lean` proves that the exceptional radii are countable. `Tube.lean` proves the modular limit. `AllCone.lean` transports a small regular square tube to every requested depth and height in one boost.
* `Table/Tile/Cone.lean` is the main entry for `raycut.md`. Use `UniqueCFT.Modular.Table.Tile.cone K D v hm h ha hb`. The input `h` supplies the actual arm law, equality of the arm slope and the strip rate, and `Rows` for almost every positive radius. Each row uses one fixed plateau height and all integer widths.
* `Table/Tile/Layout.lean` certifies the simultaneous modifications at a finite set of actual step boundaries. A single quadratic margin controls the terminal disk and the entire following arm. For a support radius B and step at most one, the physical length per copy is bounded by `24*(2*B+2)`. `Seam.lean` proves relative closure from the finite terminal merge and strictness. `Expense.lean` and `Bound.lean` give the signed cap difference plus the terminal merge. `Select.lean` uses the pressure comparison to select one marked copy.
* `Table/Tile/Fixed.lean`, `Shrink.lean` and `Series.lean` take the long-word, shrinking-step and extreme-speed limits in order. `tested_of_synchronized` takes the existing gluing, tube duality, synchronization, extension and linear cap data. `Tile.Payment` and `Modified.of_payment` compare the actual modified pair to the flat one through a common smaller guarded pair. The two payment estimates of `tile.md` (5), the short-period bound and their geometric inputs still have to be supplied on the physical net.

## Single spike

* `Conformal/Modular/Table/Spike/Result.lean` gives `UniqueCFT.Modular.Table.Spike.cut_le_of_spike K D h hc hb ht` for `hair.md` §2. Its input is a continuous profile with bounds A and B and the cut inclusion for each continuous majorant of height at most B attaining B at zero. The original cut is then included. `Spike.Narrow.strong` controls the whole positive flow of shrinking spikes at each real time. A finite set of distinct horizontal translates is chosen close to a common finite-energy vector by separability. The total squared displacement is bounded by the energy of the constant profile, independent of the number of copies.

## Verification and next step

Use `./check UniqueCFT/<module>.lean -DwarningAsError=true` from `output/`. The latest `./check ../draft/TwoPointCheck.lean -DwarningAsError=true` verified 1,523 theorem declarations across 171 modules and checked 14,886 imports for forbidden challenge and reference dependencies. The audit includes neighboring rail, planar duality and affine-cover modules and permits only `propext`, `Classical.choice` and `Quot.sound`. The layer scan passed on 4,604 files. The coordinator handles the whole build and Comparator verification.

The guarded rectangle and the spike approximation are connected to downstream geometric modules. The physical payment estimates in the ray cut and the construction of the common pulse rows remain separate assignments.

## 径向变分

主端修复 `Geometry/Polygon/Symmetry.lean` 后，本轮已严检 `Entropy/Inner/Radial/{Symmetry,Chart,Jacobian,Regular,Density,Derivative,Variation}.lean` 和 `Lattice/Inner/Radial/Variation.lean`。与 coulomb 的壳层分解、下界一起，给任意 `CriticalState ν` 的 `FiniteArm.radialFormula ν` 及 `radialLower ν hp : RadialLower ν p 8`。原格平均弧权的上界为 `Lattice/Inner/Polygon/CapMean.lean` 的 `PolygonLabel.capMean_base`。

## 柱外与底部

本轮已严检 `Entropy/Loop/Column/{Mutual,Drop}.lean`、`Entropy/Inner/Far/{Size,Top,Bottom,Cut,Barrier,Guard,Branch,Group,Trim,Complement,Packing}.lean`、`Lattice/Inner/Far/{Bottom,Side}.lean`。用 `Sweep.Column.split` 将中央费用拆为两项，底部互信息差由 `Inner.Far.Column.exists_bottom_bound ν` 控制，柱外双侧截带及四个切圆由 `exists_side_bound ν` 控制。已交 coulomb 装配。

## 角扫动

`Entropy/Loop/Corner/PivotCost.lean`、`PivotClock.lean`、`PivotIntegral.lean` 已严检。固定两端点，角从零增至直角，`Pivot.time` 取各点在图上的首入角。`Pivot.cost` 是该角下单侧与对称压力之差，已证非负、可测、逐点有界、沿曲线可恢复。`integral_cost` 以原格有限窗口的正反两次扫动控制该差额积分，已交 hankel 做零极限。

## 混合端值

`Entropy/MatrixRecordClosure.lean`、`MatrixRecordDense.lean` 已严检。受限强星恢复 `Kosaki.recover_record_dense` 在任意读数坐标的块代数内取统一有界逼近，范数至多为极限算子范数加一。`Lattice/Strip/Window/Mixed/Lower.lean`、`Upper.lean`、`Lattice/Curve/MeasuredSite.lean`、`MeasuredAverage.lean` 严检通过，几何分离给窗口平均下界及有限性。与 sweep 协作对接实际的 `InnerComparison`、`OuterComparison`，与 gaussian 对接重建网的混合端。

上述各文件均未合并，全题公理审计和 Comparator 由主端负责，旧节中的审计数字限前轮。

## 混合端值续

`Lattice/Curve/{MeasuredOuter,Measured,MeasuredLift,MeasuredNear,MeasuredStage}.lean`、`Model/Loop/{MixedLower,MeasuredPatch,MeasuredUpper,MixedUpper,MeasuredCollar,MeasuredLimit}.lean` 已严检。`FixedArmLimit.measured_limit` 已给正距、可覆盖边界的实际混合窗口平均收敛至重建网互信息，所需局域对偶为双侧 `MixedExact`。`mixed_upper_exact` 与 `mixed_lower` 为单侧放大或者取下界版本。`Model/Loop/Puncture.lean` 的 `GNS.exact_puncture` 与 `Conformal/Collar/Exterior.lean` 的 `Curve.exterior_test` 已严检。

## 切点分隔

经主端及 ward、scale、finite_mixing 对齐，`Entropy/Curve/Gate.lean` 的 `Gate.Opens.deep` 改为相对已钉扎的 P 要求 `g.separated g.hole (P ∪ (U∪B))ᶜ`。`Entropy/Curve/GateFinite.lean` 的 `Opens.initial` 显式用 `∀ i∈X, p i∉P`，在 `.finite` 裁剪后自动恢复。适配 `Lattice/Curve/RegionInner.lean`、`Lattice/Loop/ContactGate.lean`，复检 `Entropy/Curve/GateClip.lean`、`Lattice/Curve/{Decomposition,BridgeBound}.lean`。`Lattice/Curve/Separator{,Radius,Stone,Piece,Slot,Wing,Gap,Cut,Shield,Gate,Price,Bridge}.lean` 给 `Separator.bridge`，从连续分隔函数的有限多处凸切点构造实际有限桥，允许满测半径、无界远部及槽与已钉扎区域相接。以上均通过单文件严格增量编译。law 与 ssa 接反演。

## 合成压力

`Entropy/Repair/Join/Window{Cost,Weight,Payment}.lean` 与 `Lattice/Loop/Window{Cap,Limit}.lean` 已逐文件严检。`AngularProbe.referenceCost_small h hl hs ha hr he hw` 以实际保留斜率、臂预算和端点功估计给两种半径次序的 [3β/8, β/2] 合成双肩压力代价的 `VanishingMajorant`。点态上盖为 8 倍孤立楔差额与半径加权圆盘薄片之和加 16 倍对肩尾功。已交 rigidity_gap 与 conformal_gap。上述本轮文件均未合并。仅核验单文件，主定理公理及 Comparator 归主端。

## 第一种双翼

`Lattice/Loop/Splice/{Wall,WallFlex,WallAxis,Series,Distant,Thicken,Tip,TipLocal,TipGrowth,Extend,Envelop,Enlarge}.lean` 已逐文件严格增量核验，未合并。`Splice.Guard.series h hl`（`hl : 4*r ≤ L`）给双站切口的同步扩张族。真实原翼在横截附近保持圆冠形状，远处分开以有限圆网扩张。每一条扩展翼包含原翼，落于双倍开角和双倍曲率的上界内。profiles 的 `Wall.grow` 控制每一中间态，finite_mixing 给 `Guard.remote_room`、`GNS.countable_splice` 和 `Wall.gate_opening`。gaussian 负责在这一族上选择参数并给 `SpliceControl`，不需要声称原窄翼本身满足 `SpliceTransfer`。

## 有限多点核

`Conformal/Radial/{ProductLocal,MarkFamily,MarkSpacing}.lean`、`Model/Report/Null/{MarkPosterior,MarkFactor,MarkAverage,MarkDefect,MarkProduct}.lean` 已严检。有限标记逐表投影差至多为标记数乘各项上界之积，再乘三倍 `Reach.budget`。任意逆幂精度由统一的 `productWidth` 和 `defect_decay` 得到。`Radial.Mark.product_limit` 与 `product_kernel` 已把每个有限非平凡标记集的实际三级投影乘积接到 `primaryValue`，参数顺序 `hμ hcf h hL hb hx u`。central 负责共用的标量球面半径无关、连续性和反演。

`Conformal/Radial/MarkWard{Flow,Center,Map,Motion,}.lean` 已严检。`Radial.Mark.product_ward hμ hcf he hd` 以核在分离域上等于 `primaryValue` 和逐点可微推出 `Ward.WardLaw 0 K`。整体平移后施加有限共形运动再撤回平移，求导基点始终固定，允许标记在反演中心。已交 variation 和 ding。

## 外部格和

`Lattice/Report/Arc/Far/{Sample,SampleExterior,SampleSum,SampleLevels}.lean`、`Model/Report/Null/FarSum.lean` 已严检。`Sample.of_truncate` 与 `Entry.summed` 给与 `Profile.Scheme.whole_sum` 相同尺度下的严格格距、尺寸上界、网格点计数与未除体积的任意逆幂格和误差。`Null.far_sum` 装配 `Framed` 与有限阶保谱截断。初次写 `SampleExterior` 时与 locality 在 `Far/Exterior.lean` 发生并发文件名冲突；我改用 `SampleExterior.lean`，locality 的原 `Exterior.lean` 已由其恢复并严检。后续新建前须检查路径并避免同名。上述均未合并。

`Model/Report/Null/{FarMarkedSum,FarSeries}.lean`、`Analysis/Rigidity/Profile/Exterior{Linear,Family,Window,Sequence}.lean`、`Analysis/Rigidity/Ward/OrderBound.lean` 与 `Model/Report/Profile/OuterFrame.lean` 已逐文件严检。实际三级外槽与真实局部观测量的未截尾格和由 `LevelFamily.far_series` 降至固定有限能级和固定外截幂，任意偏移采样列有效。广义本征列在模不超过一时至多多项式增长，`Profile.exterior_sequence` 将任意有限组不同空间的截尾格和化为各核的未截尾积分。`critical_real` 给 `realCoupling`、`realTable` 的 `Scheme`，保持每槽的 `Frame` 等级。

`Lattice/Report/Arc/Far/SampleFirst.lean`、`Analysis/Rigidity/Profile/ExteriorCompact.lean`、`Analysis/Rigidity/Ward/DiscardExterior.lean` 与 `Model/Report/Profile/Outer{Eval,Sample,Integral,Discard}.lean` 已逐文件严检。两处谱截断 `FarMarkedSum` 与 `FarSeries` 已复检加强为 `insert 3 (retainedLevels ...)` 或一般 e₀，利用减去 M₃L₃V 后其余能级不变，保证截断低于 3 或三级为空时不丢主项。`outerSample` 接通 Slot=none 的实际投影，`outer_integrated` 纳入 central 的 `outer_bound`，`outer_discard` 利用 orbit 的 `outer_radius` 与真实位置固定性，在双偏移的体积方向消去所有 e>3。剩余为 `Frame.output G 3 V` 的实表积分；由 ward 的 `PairIntegral` 接到 `Ward.regulated`。上述文件未合并，未做联合审计。

`Model/Report/Null/PairDiscard.lean` 已增量严检。对任意 d>0 和任意分离格点构型，`LevelFamily.pair_discard` 给完整外部格和减 `Ward.regulated` 的有限移位可消去性。使用真实后验、密度的低级读数为零、三级转移本征与标量子空间位置；这些由 central 在 `Model/Report/Spatial/ArcExterior.lean` 通过 ArcFrame、ArcDensity 等具体对接。第一遍因 ward 的 PairIntegral 尚在排队而未载入，待其严过后再次核验通过。本文件亦未合并，公理与 Comparator 核验由主端执行。

## 链上速度

`Analysis/Rigidity/Velocity/Current{Energy,Rate,Balance}.lean`、`Circuit{Parcel,Basis,Amount,Fits,Mild,Strength,Reset,Minimax,Rows,RowCost,Uniform,UniformExtra}.lean` 已逐文件严检，均未合并。全电流由正向运输直接得到任意下界为一的速率下的有符号能量下界。`Circuit.amount_estimate` 将单个零和有限包的有符号速率项与实际速度配对相差控制为角误差乘维数平方根乘包费用。`Sparse.mild` 仍需各包合计的有符号工作下界。`CircuitStrength` 和 `CircuitReset` 证明强张力子区间的两端通量矩与全链按弱边重置后的矩估计。最重要的 `Circuit.Sparse.uniform` 用有限维凸分离将任意给价下的稀疏分解提升为同一分解逐切同时控制，支持数与常数保持；`Sparse.uniform_extra` 用第二次零价合包，允许任意有限维附加零和记号，不依赖各切点上附加记号预先消失。下一步需结合实际有限点选择和带权速率消去负功。上述仍属速度链的局部引理，未证明最后的 `AnalyticMotion`；最终公理及 Comparator 归主端。

## 自由端点

主端切换到逆树对数速度与自由端点费用。末轮 `Analysis/Rigidity/Chain/Tariff{Split,Cut}.lean` 已逐文件 `./check ... -DwarningAsError=true` 严过，未合并。`Tariff.tight hs hv hw hb hn hu hp` 由任意正利润路径给同一长度下利润最大的、每条边均满足 `fee < |edge| + cap + cap` 的正长度正利润路径。证明使用 coulomb 的 `Tariff.maximal` 与最短正利润边数。已交 gaussian 接 `Chain/TariffBound.lean` 和主端。主端 15:48 UTC 命令本组结束，已无运行的自属编译进程，未做全库审计或 Comparator。旧节关于速度链逐切备用方案的下一步可暂缓。
