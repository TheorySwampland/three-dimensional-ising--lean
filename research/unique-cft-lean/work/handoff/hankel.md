# Radial positivity, observation estimates and pulse geometry

Checked on 2026-12-15 at 12:01 UTC. All file references below are relative to `output/UniqueCFT/`. These results contribute to the main theorem. They do not prove the unconditional uniqueness claim.

## Radial comparison

* `Analysis/Hankel.lean` gives `RadialRP.hankel_derivative`, `.strictAntiOn_or_coulomb` and `.strict_or_coulomb`. The explicit inputs are pointwise radial reflection positivity, C¹ regularity and monotonicity on the open positive half-line, and decay at infinity. The strict alternative gives `2 * K (2*t) < K t` at every positive scale.
* Start with `Analysis/RadialAverage.lean` for the interfaces. `RadialAverageIntegral` integrates a difference of two radial slices on the transverse plane. `HankelDifference` gets a positive plane kernel by taking adjacent differences before integrating. `HankelOrder` and the mean-value argument in `Hankel` pass to the derivative and handle its zero set. The Ising specialization and the exclusion of the Coulomb alternative are separate results.

## Gaussian and lattice estimate

* `Observation/Rotation*`, `Concentration*` and `InverseMoment*` prove the rotation law, exponential comparison, change of measure, and high positive and inverse moments. `Gaussian.moments_localEnergy` allows a true external observation law and differentiates only in the interior variables. `Signal.Orthogonal.moments_of_localization` and `Lattice/Observation/Window.lean` specialize the estimates to orthogonal spin profiles.
* `Observation/Erasure/` contains the two-replica change of measure and the event and mass estimates under `Erasure.Experiment.Estimates`. `Lattice/Observation/FourthWindow.lean` supplies the volume fourth moment on an intact embedded window. `Lattice/Observation/HitLaw.lean` gives `Erasure.sum_sq_hit_conditional` using conditional Bessel estimates. `Lattice/Observation/ArrayEstimate.lean` and `SpatialRange.lean` turn deterministic dose and visibility hypotheses into the needed local experiments. `Observation/Erasure/Spatial.lean` allows non-invariant finite subspaces of L².
* The entry point for the physical grid is `Conformal/ObservationBoundRangeAligned.lean`, theorem `Observation.Spin.AlignedGrid.exists_band_decay`. Use the given subsequential limit, its scale covariance, `1/2 ≤ Δ ≤ 3/2`, and any nonnegative decay order. One constant works for all aligned grids with `ChartBounds`, `512 ≤ s.M`, an unfrozen cell, any deterministic mask and either model label. For each microscopic index let the ambient free box tend to infinity first. The box field is built from the full model and the masked true input.
* `ObservationBoundRangeScale` gives the exact normalization and `tendsto_doseFactor`. `RangeLayer` proves local positivity and a uniform upper bound across layer interfaces. `RangeRing` uses the rounded transformed center, width `d = floor (s.M * G.bandLength n c / 64)`, and outer radius `5*d`. `RangeSupport` proves the two zero profiles needed for the partition comparison. `RangeSite` bounds the model dose inside the outer ball, the input dose at sites touching that ball, and the dose from below on even reporting sites. `RangeBox` gives `Spin.linear_boxArray_eq`. The full screening application in `Conformal/ObservationBoundReduction.lean`, `Spin.exists_screening`, now uses this result for both signs. Its inputs are just the actual subsequential limit, scale covariance, a separated correlation kernel and an integer order.

## Path step

* `Conformal/Deformation/PathSpace.lean` supplies `SpatialPath`, `.site_ae`, `.embed_linear` and `.connects`. The single finite-dimensional space at each mesh contains the original report and every stage. `PathSplit.lean` gives `.part_ae`, `.input_ae` and `.step_of_cut` by restricting each profile to a measurable set and its exterior. The remaining analytic premise is a uniform local log change for every sufficiently large box at every mesh, with profiles equal outside the changed patch.
* `InputStep.lean` gives `PatchStep.input_step`, `.zero_input` and `.last_input`. `InputStage.lean` keeps the same support and dose under a change of regular map. `InputCover.lean` treats the free-box cover of the input image. `InputReport.lean` gives `SpatialPath.input_reports` for the true input acting as its own model. The status of the global and local one-step application can be checked in `PathStage.lean`. Its `SpatialPath.step_of_stage` combines the model and true input reports, internal pairing, exact cut and free-box passage. Its remaining premises are deterministic stage data, the actual subsequential limit with its scale covariance, and bounds for the field dimension and loss.
* When resuming, inspect `Conformal/Deformation/PathBounds.lean` and the consumers of `SpatialPath.step_of_stage`. The three relevant paths are a global mask, a shifted global input, and a masked local chart. Use `fullStage_const` and `chartStage_const` together with `StageBound.with_regular` and `.indicator` on the actual inputs. Check `work/OBSERVATION.md` before taking over any active assignment.

## Pulse geometry

* `Geometry/Pulse/Step.lean`, `StepFrame.lean`, `StepContinuity.lean` and `StepSlope.lean` construct the periodic moving frame with a stationary shoulder on both sides of each step. The endpoint identities, odd dependence on curvature, uniform bend and drift errors, and sharp Lipschitz bound are exact. `Entropy/Pulse/Velocity.lean` passes the bound to a word and `Ridge.lean` proves the two-rail separation estimate by evaluating the quadratic remainder at a shifted midpoint.
* `Geometry/Pulse/Develop.lean` uses full closed causal shadows to define a planar development. The static disk and arms coincide with the developments of their time-zero sections by `DevelopPlane.lean`. The bridge to the planar contact algebra goes through `Entropy/Pulse/Plane.lean`, `Develop.lean` and `Net.lean`.
* `Geometry/Pulse/Rails.lean` defines the growing exterior wedges and the common interior channel. `RailPair.lean` and `RailGuard.lean` support one-sided comparisons with a common shrinking and stationary shoulders. `RailCap.lean`, `RailTail.lean` and `RailReserve.lean` handle the fixed cap, the far planar truncations and compact cyclic reserves. `RailChannel.lean`, `RailDisk.lean` and `RailDiskTail.lean` test the two stationary disks against the open channel and the common tails. The word specialization is in `Entropy/Pulse/RailDisk.lean`.
* `Entropy/Pulse/RailGuard.lean` is the intended entrance for the guarded family. `RailTests.windows` needs compact matrix tests only on the two exterior wedges, fixed tails and distant truncations. It supplies all compact support, reserve, separation, cyclicity and monotonicity premises of `RailWindows`. Its remaining inputs are a rejoining identity and four finiteness or window bounds. The older `RailWindows.lean` uses a stronger bounded-open approximation premise for unrestricted rail pairs.
* `Geometry/Pulse/RailDual.lean` transports cut duality to both null planes. `Entropy/Pulse/RailJoin.lean` gives `guarded_rejoin` from `CutData` and a one-sided geometric gluing inclusion for each guarded pair. `Geometry/Pulse/Slice.lean` and `RailSlice.lean` give a common strict Lipschitz graph containing both entire seams. `Entropy/Pulse/Propagation.lean` records the time-slice property separately.
* `Geometry/Pulse/SliceRegion.lean` classifies all graph contacts against both cuts. `Tilt.lean` proves cofinality of shallow planes for all compact subsets of a bounded Lipschitz cut. Through `Entropy/Pulse/RailCompact.lean` and `Conformal/Modular/Table/RailTests.lean`, horizontal approximation plus the kinematic motions give all four classes of compact tests.
* `Entropy/TypeI/{Units,Coefficient,Split}.lean` constructs the repeated matrix coefficients and proves recovery by slicing an intermediate type I factor. `Corner.lean`, `Resolution.lean`, `Complement.lean` and `Reverse.lean` turn a complete system of matrix units on the acting side into the required commuting system. `Transport.lean` moves the annular estimate across a Hilbert-space identification. `Lattice/Planar/SplitStage.lean` proves the inclusions, mutual commutation and joint exterior measurability for two adjacent physical updates.
* `Entropy/Pulse/SeamSplit.lean` covers the entire first seam in one tilted chart. `SeamCenter.lean` derives generation of the global algebra by a cut and its opposite via the bounded profile translation law. `TiltLocal.lean` gives the stronger local theorem `repair_bounded_panel`. A vertical panel from any common lower level to the first seam suffices. The two tests need only agree with the target algebra on a neighborhood of that panel. `TiltPanel.lean` and `TiltWindow.lean` in the geometry directory choose three nested strips. Two different strictly spacelike graphs control their compact tests and the remaining annulus.
* `Lattice/Planar/Rejoin.lean` consumes `Records.localSplit` and `Records.thickDual` to give `Records.annularSplit`, `Records.annular_plane` and `Records.rail_rejoin_of_plane`. The actual time-zero disk identification, subsequential limit and cut kinematics suffice for this rejoining identity. In `Conformal/Pressure/PlanarWindow.lean`, `WindowRoom.physical` gives `RailWindows` from the geometric window room, disk identification, unit vacuum, reflection and rail motion. The separated window input has since been discharged in `Conformal/Pressure/Remote.lean`. The weak-premise route is preferred over `Conformal/Modular/Table/RailWindow.lean`, which leaves the geometric repair and four estimates exposed separately.

## Exterior estimate

* `Geometry/Pulse/LineBox.lean`, `Entropy/Pulse/Short/Box.lean` and `Lattice/PressureExterior.lean` give `StripWindow.exists_exterior_bound`. This is uniform in the rectangle, buffer width and finite matrix detector. The comparator is the full open exterior. A finite-volume bound on the longer side transfers first to bounded open subwindows and then to the exterior by compact matrix exhaustion.
* The explicit-parameter sum theorem in `Entropy/Pressure/Packing.lean` is now `Direction.sum_all`. The pointwise-on-a-finset theorem in `Entropy/Pulse/Spread.lean` retains the name `Direction.sum`. This removes a duplicate declaration detected in the combined import audit.
* `Lattice/Isolated/GeometricHeight.lean` changes the scale parametrization of the two-shell record while preserving its cut and screening identities. `ExteriorOdds.lean` gives arbitrarily small logarithmic cross ratios uniformly over all volume and background fields. `ExteriorShell.lean` splits the two endpoint costs and retains one additional label cost. `Isolated.exterior_ratio` gives the exterior entropy bound for every pair of finite sets separated by a sufficiently large radius ratio. `Tail.lean` applies the sampling geometry of `TailGeometry.lean` to give `Isolated.tail` and `Isolated.smallTail` in the exact quantifier order needed in `Isolated.average_transfer`.
* The most recent combined `./check ../draft/PulseCheck.lean -DwarningAsError=true` accepted 14,878 imports and 208 sampled declarations, including `WindowRoom.physical`, the actual local split and rejoining identity, both direction sums, the full rectangular exterior bound and the scaled tail. `./layer` reported no violation in 4,611 files.

## Final checkpoint

* After the combined audit, five new unmerged files passed individual `./check <file> -DwarningAsError=true`. These are `Entropy/Pulse/Short/Buffer.lean`, `Geometry/Pulse/RemoteBox.lean`, `Entropy/Pulse/RemoteCut.lean`, `Conformal/Pressure/Rectangle.lean` and `Conformal/Pressure/Remote.lean`. They are not included in the 208 declaration audit yet. The last two should be imported by the eventual pressure synthesis. No Lake build or Comparator run was performed here.
* `Entropy.Pressure.separated_remote C r D e he hd s n` works for any `s : Rails b L` and every n. The translated rectangular dual used here needs only the existing `Notch.Outer`. `WindowRoom.of_rooms C r D e he hd w hp` produces `WindowRoom C b L` from the physical realization and disk identification, `w : RailRoom C b L` and plain local rooms `hp`. The three local room inputs in `RailRoom` and the unrestricted plain input remain for the synthesis.
* The next declaration is a horizontal transport theorem for `LocalDensity` in a fresh `Conformal/Pressure/Plain.lean`, using `Pressure.horizontal_opposite`, `Direction.translate`, `chargeAt_fixed` and invariance of the integral under translation. It should derive plain rooms from `∀ L, RailRoom C b L` by moving both rails to a longer interval, placing the query point in its interior and restricting tests from the join to the lower wedge. No file has yet been started for this step. Coordinate with finite_mixing. Extend `../draft/PulseCheck.lean` to include the five new modules and rerun the combined audit before claiming that coverage.

## Verification

From `output/`, run each source individually with `./check UniqueCFT/Conformal/ObservationBoundRangeAligned.lean -DwarningAsError=true` or the corresponding source path. The independent audits are `./check ../draft/HankelCheck.lean -DwarningAsError=true` and `./check ../draft/RotationCheck.lean -DwarningAsError=true`. The last runs checked 21 declarations across 4,857 imports and 104 declarations across 14,043 imports, including `Spin.exists_screening` and `SpatialPath.step_of_stage`, respectively. They reject the top-level Reference module and any Challenge module and permit only propext, Classical.choice and Quot.sound for the sampled declarations. Final whole-project build and Comparator audit belong to the coordinator.

## 接续记录

2026-12-15 12:38 UTC，以下为本轮未合并文件，相对 output/UniqueCFT。各文件均只用 output 下 ./check 路径 -DwarningAsError=true 单独增量通过。本轮未重编整库、运行联合公理审计或 Comparator，未提交，未动上游。未证明整个唯一 CFT 主结论。

* Geometry/Pulse/RailPad.lean、Conformal/Pressure/Plain.lean 通过原轨两端延长、水平严格保真空搬运和内侧约束，得 RailRoom.plain，无须独立 plain 输入。已接 Model/RailSchedule。
* Geometry/Pulse/Short/{Flatten,Interior,LocalClear}.lean 中前两文件增加原接口的强版，允许零剪切及任意小的宽高。SliceClosure.lean 在 Geometry/Pulse 下，闭包与图上外点严格分离。Entropy/Pulse/Variation/{Arms,ArmClear}.lean 从 StationGraph 得两真外臂对标记内段严格分离。Conformal/Pressure/Budget/{Arm,ArmSide}.lean 给上轨和换向下轨的局部密度，Conformal/Pressure/Variation/PhysicalPrice.lean、Model/SidePrice.lean 已给 GNS.completed_side_prices hμ hR hc ht d c V s，ht 仅为 ThinRange。平衡切线 h.side_prices hR hα ha s V c 无需独立预算或 RailSchedule。反射接后续。
* Conformal/Pressure/Variation/{LensMap,Lens,ChartMap}.lean 将一对实际放法在同一物理坐标下变换。LensMap 保全真空读数、有限测试、并、交换子。上下侧共用 zoomMap，lensMap 还原初始盘框。Chart.map_old、map_new、map_initial、map_final、map_screen 交 harmonic 接入窄开口。
* Entropy/Loop/Fillet/{Jacobian,Weight,VelocityIntegral,VelocityBound,Integral,FluxBound,Flux}.lean 给两种压力权的精确换元、绝对值界及真实联合可积性。Fillet.integral_velB 与 integral_velS 使用物理 j 的 Ioi 0 可积性。flux_integrable_b h hi hg hf hs hu hb hη 与 flux_integrable_s h hi hg hf hs hu hb hη hv 使用 StripEntropy、UnitForce、Balance、ForceControl。excursion 接剩余角势。对 UnitForce 和 Balance 的实物证明须另核对 full、sweep 等组。

2026-12-15 13:11 UTC 继续更新。下列未合并源码相对 output/UniqueCFT，均仅做单文件严检，未合并审计。

* Entropy/Loop/Corner/Pivot{,Tip,Gain,Average,Graph,Vanish}.lean 与 Lattice/Loop/Corner/Pivot{,Limit}.lean 已严过。固定端点竖直切槽分离扫入翼和扫出翼，用两项 Tipped 的几何覆盖对任一放置把四熵差压至 C (1+log(2+T))。经 twopoint 的 PivotIntegral 和 undertaking 的 PivotChange，Pivot.plane_graph_eq ν hs 以 CriticalState 和 s≥0 给出几乎每个角 β 与每条图上几乎处处的 inside = pressure，含圆角与尖角。sweep 接旋转搬回肩图，full 接 UnitForce。
* Lattice/Report/Reverse{ArrayShift,BackShift,Shift,LocalGap}.lean、Speed/{Residue,Relocate,Reindex,Extend,InputShift,InputReindex,InputDecay}.lean 已严过。从有限表平移和任意穷尽一致出发证明 Allowed.Follows.reverse_shift 及 Site ≃ Site × Index n，给实际 hy.fine_reindex 和 hy.rule_reindex 并延拓到 D.inputs。Step.inputs_reindex w hw 在充分大 n 处对所有 D 与闭域输入 u 同时给两类无穷和的精确有限括号读数。只要求 hw : w.value^3*(3/4)<1。
* Lattice/Report/Lift/{FiniteBack,BackLimit}.lean 已严过。Lift.Mixed.reverse_limit hm hK hy hu hf x 对任意 BoxBound v C f 证明有限字母积分后验趋于 D.reverse u f x，hu 是 Wj.radial 趋向 u，hy 是合法仪器更新序列。后续将接 signedBack 和替换一枚字母后的积分式。

2026-12-15 13:26 UTC 更新。以下相对 output/UniqueCFT/Lattice/Report，均单文件 ./check -DwarningAsError=true 严过，尚未做联合公理与 Comparator 核验。这些是刚性图表的前件。

* Lift/{FineShift,SignedBack,SignedGap,SignedLimit}.lean。尺度变换精确交换 n 倍平移。以第 k 枚字母概率替换为 L.val 的带符号插入，在每个粗表 x 上与完整连续核反向后验之误差趋零。Mixed.signed_limit hm h hy hu x L k 以及 Mixed.response_limit ... 交 plane_entropy，后者已用于 Insertion/Posterior 与 Insertion/Instrument 的导数传递。
* Speed/Smoothing.lean、ReverseParity.lean 与 Speed/InputParity.lean。inputs_smoothing w hw 及 inputs_preserve w hw 给 D.inputs 上的统一径向衰减，D.reverse_parity hu hf x、D.reverse_even hu hf he x 分别给一般全反转相容和偶性。
* Lift/Pair{Input,Limit,Ratio,Output,Bridge,Tower}.lean。注意 Lift/Pair.lean 是 orbit 的无限表文件。有限观测配对定义见 PairInput，命名冲突已解决。Mixed.pair_tower hm hY hK hr hu hf O x 用现在和下一步两侧的 Mixed，给对任意 BoxBound f 的完整反向条件期望塔式。Mixed.pair_ratio 与 Fixed.pair_ratio 逐表重建，无额外几乎处处假设。后续由 profiles 的 Sound.successor 接入实际固定更新。

2026-12-15 13:48 UTC 更新。以下相对 output/UniqueCFT/Lattice/Report，均单文件 ./check -DwarningAsError=true 严过，未做联合核验。

* Lift/{EncodedInput,PairFixed}.lean。Sound.encoded_input 与 Sound.tower 对实际固定仪器及恢复的编码状态给闭域归属和有限观测塔。Polymer/Compress.lean 给 Cover.compress 的离散路径压缩界 n*k ≤ 8*n + 10*m，供 landing 的聚合物控制。
* Null/Resampling/{Definition,Normalize,Actual,Control,Energy,Distance,Coordinates,Expectation,Estimate}.lean 给 P_m(q) 的有限代数归一化及每个实线性坐标关于盒半径的多项式增长和远端指数变化界。estimate B w a q l 可交 excursion 的 row_control。Variation.lean 为 excursion 的文件，勿覆盖。
* Null/Resampling/{Exchange,Compatibility,Cross,Balance,Restriction,Span}.lean 给有限环真实大小盒平衡。balance B w a q hc hij x f 使用 Compatible w a q，从物理表的布鲁克比值可用 compatible_of_span w a q h 得，h 为各实系数落在 P.states w a 的闭线性张成。实际常数项用 compatible_of_state w a c hv。下一步接 Projection.bracket 层及平移版。

2026-12-15 14:17 UTC 更新。以下相对 output/UniqueCFT，均单文件 ./check -DwarningAsError=true 严过，未联合核验。

* Lattice/Report/Null/Resampling/{RegularEnergy,OneLetter,Bracket,Displace,ShiftEnergy,ShiftBalance}.lean。bracket_score 给任意有限盒的有序能量与全格绝对收敛平移和的恒等式，consistent_bracket 给单点梯度。RegularEnergy.shift_difference、RegularEnergy.compatible、shift_balance 给任意中心偏移的大小盒守恒。Cross.lean 已提取 mass_cross_of_add，原 Balance 已复验。RegularSpan 和 Shift 为 compact_orbit 的文件。
* Lattice/Report/Arc/Bound/{Cluster,Uniform,Component,Factor,Radius,Probability,Scaled,Mean}.lean、Arc/PosteriorBound.lean 给任意有限环任意正报告 Arc.Posterior.estimate w a q T l，即真实后验每实坐标总变差关于半径多项式增长，远端有指数变化。Resampling.Distance 已提取 law_variation 与 p_log_distance 并再严过。Arc/Represented.lean 给 Represents.regularEnergy、regular_arc。请勿与其他组的 Arc/Jet.lean 混淆。
* Analysis/Rigidity/Arc/{Jet,Derivative,Local,Uniformizer,ArcOrder,RealForm,Banach}.lean。Jet F n=F[X]/(X^(n+1))，dot 降一阶，project 的核被极大理想消灭。对 DVR 构造所有截断的商同构、局部连续映射、截断相容及 separating_jet。RealJet n 取常数项为实的复截断弧，其余系数不受限制。后续 Tangent.lean 用平方零扩张保留复导数值，Lattice/Report/Arc/JetDifferential.lean 将接 Null.Base。

2026-12-15 14:31 UTC 更新。以下相对 output/UniqueCFT，均单文件 ./check -DwarningAsError=true 严过，未联合核验。

* Analysis/Rigidity/Arc/Tangent.lean 与 Lattice/Report/Arc/{SquareLift,JetDifferential,JetFactor,JetOperator}.lean。复截断弧 RealJet (n+1) 的导数取普通 d/dt 降阶，保留常数项非实的复杂导数到 TangentJet n 平方零分量。project 为普通投影后嵌入，源极大理想杀其核。RealJet.derivative_joint、derivative_separates 分别给投影与导数、残余与导数联合分离。任意实局部代数映到 Jet ℂ n 的 ℝ 同态均唯一分解为 RealJet n，亦有通用 Differential 到连续线性映射的算子与张量形式。
* Analysis/Rigidity/Arc/{Quotient,Reading,FiniteArc,FiniteRead}.lean 与 Lattice/Report/Arc/FiniteBase.lean。QuotientRing σ f N 是 ℝ[[x]]/((f)+m^(N+1))，read_sum 直接按总次数截断。base f N h 给真实有限维、幂零阶定义上为 N+1。任意 n≤N 的消 f 局部复弧由 evaluate 实因子分解至 RealJet n，complexLift 为任意商元给一个复幂级数代表。已交 undertaking、inversion、law。

2026-12-15 14:52 UTC 更新。以下相对 output/UniqueCFT，均单文件 ./check -DwarningAsError=true 严过，未联合核验。

* Analysis/Rigidity/Gradient/{Section,Expansion,JetMap,Separating}.lean。在任意 DVR B 上，当剩余域特征零，给任意剩余映射单射的子环 S 取保持 S 的各阶剩余域截面。选超越基后分离代数扩张形式光滑，无需剩余域预先在 B 内。Gradient.separating_jet S h x hx hn 检出任一非零非单位 x 的首阶，丢弃该阶后 x 像为零，每个 S 元素的导数为零。已交 gaussian。
* Lattice/Report/Arc/{JetSeparation,JetLeg,MarkedLeg,MarkedNil,MarkedPower,InteriorLevel}.lean 与 Analysis/Rigidity/Ward/{LegError,LegLimit}.lean。D.marked_leg 将逐实坐标交换子收敛送入真实单腿 Ward，D.marked_exp_nil 用实际标记余项证明两个归一算子与单位之差同阶幂零。D.interior_flow 精确取消收缩幂，LegLimit 给移位内半径下共轭后余项的几何衰减。待接通实际 D.calibrated_leg 与 D.interior_shift 供 reflection 装配。

2026-12-15 14:56 UTC 更新。以下相对 output/UniqueCFT，均单文件 ./check -DwarningAsError=true 严过，未联合核验。

* Lattice/Report/Arc/{CalibratedLeg,InteriorLimit,InteriorShift}.lean 与 Model/Report/Null/PairLeg.lean。实际标记投影关系见 F.pairTransfer_small、F.pairTransfer_lower、F.pairSection_left。D.calibrated_leg 从交换子极限和已校准的后验单腿给整条共轭与生成元交换公式。D.interior_decay 支持任意趋无穷的尺度 n 和最终满足 s≥αn 的对数半径。D.interior_shift 将 rigidity-flux (8) 做到 n=k+i+j、l=k/(d+1)+i 的实际内球读出，残差 K*r^k*‖p x‖，0<r<1。已交 reflection 装配真实 CubeChart.arc_leg，variation 继续 Ward 提升。

2026-12-15 15:03 UTC 更新。以下相对 output/UniqueCFT，均单文件 ./check -DwarningAsError=true 严过，未联合核验。

* Model/Report/Profile/{FixedSlot,SlotRadius}.lean。fixedSlot_scalar 由 ManyLimit 的唯一性识别分离多点的物理标记。fixed_radius 对任意分离紧族给统一半径，使插入新点后固定三级槽仍与 markedKernel 完全相等。已交 ssa、locality。

2026-12-15 15:49 UTC 更新。以下相对 output/UniqueCFT，均单文件 ./check -DwarningAsError=true 严过，未联合核验。

* Analysis/Rigidity/Velocity/{Momentum,LogFactors,LogDifferential}.lean。Barrier.of_field、scalar_momentum 给动量阻断的一维实测。LogBound.log_factors、log_derivative 分别给紧集乘积的所有对数因子界及加权对数和的精确微分范数上盖。已供 reflection 的一般解析对数观察。
* Analysis/Rigidity/Velocity/{CircuitOpposed,CircuitOpposedCut,CircuitOpposedTotal}.lean。opposed_total 只对同切面短逆向与长正向的投影积加收对数差额。此路线尚缺总逆向费用界，已转 Tariff。注意一般 Circuit.Acute 不成立，二维反例取 q_i=4^(−i)(cos(iπ/3),sin(iπ/3))、v₀=q₀、v_i=q_i−q_{i−1}、v_n=−q_{n−1}。每个非零正包必须自 0 开始，因 ⟨q_i,v_i⟩<0，且非零常前缀不能跨连续六个切面，故最后原子所在包至少需 n/6 支撑。已告主端及相关人员。
* Analysis/Rigidity/Chain/{UniformGradient,PairGradient,PairWitness}.lean。uniform_gradient 对紧参数上解析零点族给同一正梯度幂，pair_gradient hf hz K 处理任意范数不超过 K 的泛函及正负值，已供 law 的 pair_small。pair_witness 从同一估计分离凸集，给任意解析残差局部近似原像 v，‖v‖≤‖f x‖^η 且 ‖Df x v−f x‖≤‖f x‖^(1+β)，无需对称性。Tariff 实际速度由其它组继续装配。

2026-12-15 15:51 UTC 收尾。Lacia 本轮 134 份改动过的正式源码共 10,040 行，均已在 output 下逐份 ./check -DwarningAsError=true。重检了 Distance 增补后的 Expectation。核对下列文件与对应 .olean 均在，缓存不早于本文件源码及直接导入的本库源码，未检传递依赖的完整重编、全链公理或 Comparator。本轮无个人在跑进程。以上均留在未合并工作树，未改上游题面或公共聚合入口。早期 Cost/Circuit 课题已由主端转为 Grove 与 Tariff，一维或带前件的旧支勿作全题结论。真实总接线和核验由主端负责。

清单相对 output/UniqueCFT，花括号按文件名展开，统一省去 .lean 后缀。

```text
Geometry/Pulse/{RailPad,SliceClosure}
Geometry/Pulse/Short/{Flatten,Interior,LocalClear}
Conformal/Pressure/{Plain}
Entropy/Pulse/Variation/{Arms,ArmClear}
Conformal/Pressure/Budget/{Arm,ArmSide}
Conformal/Pressure/Variation/{PhysicalPrice,LensMap,Lens,ChartMap}
Model/{SidePrice}
Entropy/Loop/Fillet/{Jacobian,Weight,VelocityIntegral,VelocityBound,Integral,FluxBound,Flux}
Entropy/Loop/Corner/Pivot{,Tip,Gain,Average,Graph,Vanish}
Lattice/Loop/Corner/Pivot{,Limit}
Lattice/Report/Reverse{ArrayShift,BackShift,Shift,LocalGap,Parity}
Lattice/Report/Speed/{Residue,Relocate,Reindex,Extend,InputShift,InputReindex,InputDecay,Smoothing,InputParity}
Lattice/Report/Lift/{FiniteBack,BackLimit,FineShift,SignedBack,SignedGap,SignedLimit,EncodedInput}
Lattice/Report/Lift/Pair{Input,Limit,Ratio,Output,Bridge,Tower,Fixed}
Lattice/Report/Polymer/{Compress}
Lattice/Report/Null/Resampling/{Definition,Normalize,Actual,Control,Energy,Distance,Coordinates,Expectation,Estimate,Exchange,Compatibility,Cross,Balance,Restriction,Span,RegularEnergy,OneLetter,Bracket,Displace,ShiftEnergy,ShiftBalance}
Lattice/Report/Arc/Bound/{Cluster,Uniform,Component,Factor,Radius,Probability,Scaled,Mean}
Lattice/Report/Arc/{PosteriorBound,Represented,SquareLift,JetDifferential,JetFactor,JetOperator,FiniteBase,JetSeparation,JetLeg,MarkedLeg,MarkedNil,MarkedPower,InteriorLevel,CalibratedLeg,InteriorLimit,InteriorShift}
Analysis/Rigidity/Arc/{Jet,Derivative,Local,Uniformizer,ArcOrder,RealForm,Banach,Tangent,Quotient,Reading,FiniteArc,FiniteRead}
Analysis/Rigidity/Chain/{UniformGradient,PairGradient,PairWitness}
Analysis/Rigidity/Velocity/{Momentum,LogFactors,LogDifferential,CircuitOpposed,CircuitOpposedCut,CircuitOpposedTotal}
Model/Report/Profile/{FixedSlot,SlotRadius}
Analysis/Rigidity/Gradient/{Section,Expansion,JetMap,Separating}
Analysis/Rigidity/Ward/{LegError,LegLimit}
Model/Report/Null/{PairLeg}
```
