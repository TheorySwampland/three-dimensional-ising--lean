# 真空谱与虚时间

工作目录为 [output](../../output/)。本角色独占 [Field/Spectrum](../../output/UniqueCFT/Field/Spectrum/) 与 [Conformal/Spectrum](../../output/UniqueCFT/Conformal/Spectrum/)，命名空间 `UniqueCFT.GNS.Spectrum`。截至 2026-12-15 10:04 UTC，两目录内到 `Conformal.Spectrum.Limit` 的全部文件都通过 `./check <文件名> -DwarningAsError=true` 增量验证。该末端导入本组所有已核验文件。主定理的 `#print axioms` 仅为 `propext`、`Classical.choice`、`Quot.sound`。

## 真实谱与时间

* `Field.Spectrum.Positive.positiveSpectrum` 从 Wightman 谱公理推到 GNS 完备化上的任意闭未来方向，包含光线。先投影负频的标量 Schwartz 波包，再以尾坐标平移和 Fourier 支集把该波包作用于任意词的内积化为零。`Product`、`Bound`、`Twist`、`Cutoff`、`Continuation` 由紧频率核构造正谱方向上半平面强连续的全纯收缩延拓。
* `Conformal.Spectrum.Vacuum` 的 `heat R e he` 与 `axis R e he` 是同一延拓的虚时间截面和全轴，实边界为 `GNS.translation`，真空固定，生成元二次型非负。`Tube` 做三轴合成及实边界框架。`Adjoint` 证反射伴随与虚时正收缩，`Smoothing` 证任意阶导数估计。
* `Physical` 的 `timeHeat R` 取 `Diamond.time` 为时间，`spacetime_control`、`momentum_control`、`timeHeat_mem`、`timeHeat_bound`、`timeHeat_continuous`、`timeHeat_graph_tendsto` 给出各轴图范数共域及平滑控制，供 `Conformal.Domain.Axes` 等使用。
* `Field.Spectrum.Cluster` 把 R4 推广到任意二个 GNS 向量。由此 `Conformal.Spectrum.Ground.ground_iff` 证零能空间为真空直线。`Limit.timeHeat_limit` 证明长时强极限是真空投影，先由中点反射与收缩证 Cauchy，再用生成元图闭和热导数上界。

## 衔接

variation 需要热交换子估计来证明磁场的自伴闭包。之后由本角色与 reflection、conformal_gap 对接实际整面 germ 的 OS 空间及 GNS 等距满射，重点为实时间与虚时间矩阵元的一致性。待证内容并非额外公理。接力时先查新文件和这几位的交接页。

原先尝试的原格直接唯一性路线记录在 research-atlas-cache 中本题 `20261215-unique-cft/work/direct*.md`，未完成整链，当前使用原数学候选。

## 实际平面和热转移

2026-12-15 10:38 UTC。以上「衔接」中交换子及 OS→GNS 已完成以下部分。增量编译端点为 `Conformal/Spectrum/Commutator.lean` 与 `Conformal/Spectrum/Projection.lean`，严格检查已通过。仍待真实分离、中心插入等物理入口接线。

* `GNS.Spectrum.commutator_bound` 在热像上证明交换子界。用半步正热令场可微，对穿越热算子的轨道积分，得到锐常数 `C / (1-β)`。variation 已接入自伴性。
* `Field/Spectrum/Source` 起用命名空间 `GNS.Spectrum.Wick`。参数 `hμ : IsSubsequentialScalingLimit ν p a μ`、`h : Wick.Pair E R`、`hE : IsSchwingerFamilyOf μ E`。取 `E` 为 `IsWightmanReconstruction μ R` 给定的 OS 伙伴，增长及 Wick 配对即 `h` 的两个字段。由 OSReconstruction 原生 OS II 证明的 `strictGeneratedFullBoundary_sourcePairing` 与 Wick 唯一性，把同一 R 的各阶内积认同为紧支撑正时有序 Schwinger 乘积；`Boundary` 由傅里叶–拉普拉斯匹配的稠密性取强极限，`Realization` 由 Ising I 的实张量稠密将 OS 向量落在原 GNS 空间上。`Ordered`、`Partition`、`Total` 给出 `h.word u`、`h.total_words`、`h.word_zero`。这里 `u : OrderedTest n` 是正时有序实测试乘积。`Reflection` 证明反射矩阵元 `h.inner_word_integral`。
* `Field/Spectrum/Multiplier`、`FlatShift`、`Paley`、`ShiftPairing` 从实轴平移包与 OS II 正时间隙插入的系数中逐项识别 2π 及符号。`Minkowski` 和 `TimeShift` 给联合测试在 GNS 中的表示及平移。`Conformal/Spectrum/Transfer` 的 `h.word_heat ht u` 说明正时有序词在欧氏时间向前平移 t 的向量就是 `timeHeat R` 的作用。
* `Conformal/Spectrum/Plane` 由 reflection 的 `OrderedTest.total` 和本组 `h.total_words` 得整面等距满射。`PositiveForm` 与 `Mirror` 在 Field 层证明整个正时间 L² 反射非负及实际场反射保测。`Conformal/Spectrum/Germ` 的 `fixed_on_plane` 用平移强连续性将 germ 放进两侧闭包，反射奇部有非正反射型，故必为零。`Wick.Separates μ` 是正负严格半空间关于 `Coupling.globalGerm` 的实 L² 条件独立。locality 正在 `Lattice.Transfer.Markov` 接这个条件。
* 若有 `hs : Wick.Separates μ`，取 `D := Wick.ofSeparation hμ h hE hs`，`D.identification hμ h hE` 为 GNS 到 `Entropy.Planar.Space Coupling.globalGerm μ.toMeasure` 的等距满射，真空为常数一。`D.receiving hμ h hE t x` 是场样本空间内欧氏时间前移后的原向量。`D.transfer hμ h hE` 给 variation 的 `Diamond.Domain.Magnetic.Plane.Transfer`，由 `Compress` 证反射后平移为对合，故平移后的投影只依赖原投影。使用时可 `attribute [local instance] UniqueCFT.GNS.Spectrum.Wick.plane_le`。这些定理不含中心时间零磁场插入与 Wightman 边界的识别，`Plane.Boundary` 仍是独立输入。

最新分工转向 BW 的反酉反射，在 `Conformal/Spectrum/Reflection*.lean` 推进。

## 极限场上的无条件转移

2026-12-15 10:41 UTC。locality 的 `UniqueCFT.Lattice.Transfer.Markov` 已接通，`UniqueCFT.Conformal.Spectrum.Actual` 增量严格核验通过。在有 `hμ : IsSubsequentialScalingLimit ν p a μ`、`hR : IsWightmanReconstruction μ R` 时，使用 `GNS.Spectrum.Wick.identification hμ hR`、`Wick.identification_vacuum`、`Wick.identification_word`、`Wick.receiving`、`Wick.project`、`Wick.transfer`。无需再单独提供 `Wick.Separates μ`。这一步消去了上段「实际平面和热转移」中的实分离条件。没有消去中心插入识别 `Plane.Boundary`。

## 反射与真实磁网

2026-12-15 11:16 UTC。`Conformal.Spectrum.ReflectionNet`、`Boost`、`Dilation`、`Translation`、`Locality`、`Reverse` 及其依赖已通过同一增量严格检查。主定理与 `Wick.regularFields` 的 `#print axioms` 仅为三个标准公理。

* `reflectionMap R` 的反酉性直接来自 Wightman 反向 Wick 旋转、欧氏实性及半转。`reflectionMap_vector` 在实词逐字变换，不倒词序。`Reverse` 利用 R3 的相邻交换，另证 `Modular.Bisognano.vector_reverse`。
* `GNS.Spectrum.Edge.graph R f` 为全实词上添首字母的复线性图闭包。`Edge.localAlg R O` 是所有保持该区各紧支测试图的有界自伴算子的交换子代数。`Essential`、`Generate` 用热核与能量图逼近证明实词域本质自伴，以及 `Edge.net R he` 的开覆盖生成性。`Edge.localAlg_translation`、`Edge.localAlg_boost`、`Edge.localAlg_mirror` 分别给物理平移、Wedge 坐标 boost 及反射。`Edge.localAlg_dilation` 另需已有伸缩不变律。
* `Regular`、`Imaginary`、`Coercive`、`Range` 在热核上取大虚数平移，先证移位磁场在能量一阶图范数中的像稠密。`Weak`、`Strong`、`Locality` 将实词上的弱局域性提升为预解算子对另一场闭图的保持，从而得到两个类空局域代数逐元对易。ward 与 variation 已用 `Conformal.Domain.PlaneBoundary`、`TraceActual` 消去中心插入假设。`Edge.locality (Wick.regularFields hμ hR)` 直接给最小磁网局域性，已在草稿严格检查。
* orbit 已用 `Conformal.Modular.Bisognano.Ground` 组装最小磁网及标准楔对偶。原 `20261211-ising-kac-fold/modular/wedge.md` 只证楔交开内核网上的圆盘等式，未证最小磁网等于该网。下一步构造能由标准楔对偶控制的极大局域生成网，衔接磁网与实际平面代数。缺口为 orbit 的平面–磁场类空对易和 plane_entropy 的平面近似对偶。

## 完成网与实际圆盘

2026-12-15 11:38 UTC。以下结果均以严格增量核验，关键定理 `#print axioms` 均只用三条标准公理。

* `Conformal.Spectrum.Completion` 取相对给定磁网 `N` 类空对易且开覆盖生成的全部网之上确界 `Completion.net N`。在普通左右楔对偶时自动保持两楔。`Compact` 用单边有限子覆盖把逐点分离提升为开集局域性，`Vertical` 用空间转动与平移搬任意类空点到相对的标准楔。这个论证避免了旧稿用倾斜紧双锥做极小极大的条件问题。`Transport` 把原网在开集上的么正、反么正几何协变性传至完成网。
* `Conformal.Spectrum.CompletedGround` 的 `GNS.Spectrum.completedGround hμ hR` 取输入为 `Modular.Bisognano.ground hμ hR` 的最小磁网。`ground_le`、`completed_covariant`、`completed_left`、`completed_right`、`completed_duality`、`completed_boost`、`completed_mirror` 均不用伸缩假设。`CompletedKinematics` 提供 `completedKinematics`、`completedAxis`、`completedAxis_real` 与 `completedCutData`，最后一个尚需 `GenericPlane`。`ScaleImage` 用实词逐字缩放推出完成网的放缩协变。
* `Lattice.Planar.Exterior` 证明任意核外实有界乘子属于外部代数，plane_entropy 用该结论给 `Lattice.Planar.Dual` 的圆盘近似对偶。`Horizontal` 将平面代数经原像提升到时空，若平面与原网相对局域，则此提升在极大网内。由盘外近似对偶及开覆盖生成得到 `Completion.PlaneLocal.disk` 的精确等式。
* 两个坐标约定需显式互换。`Geometry.Pulse.position (Diamond.nullFrame x) = ⟨x 2,x 1⟩`，而 `Coupling.planeLift z=![0,z.re,z.im]`。`Conformal.Spectrum.PlaneSwap` 与 `SwapAction` 的 `Wick.orientedPlane hμ hR` 将原平面酉按换轴修正，保存真空，搬运整套乘法与局部更新。`Model.PhysicalPlane` 定义 `GNS.physicalPlane hμ hR A := magneticPlane hμ hR (Wick.planeSwap ⁻¹' A)`，给 `_eq`、`_generated`、`_dual`、`_local`、`_rigid`、`_cover`、`_straight`。
* `Model.CompletedPlane` 的 `GNS.physicalPlane_le hμ hR hp ha`、`GNS.completed_disk hμ hR hp z r`、`GNS.completedPlane_eq hμ hR hp` 和 `Model.CenterDisk` 的 `GNS.center_disk hμ hR hp D r`、`GNS.completed_disk_reading hμ hR hp D z r`，仅余 `hp : GNS.PlaneCommutation hμ hR`。Conformal 层对应 `Wick.center_disk`。`Conformal.Spectrum.Separate` 给 `Completion.PlaneLocal.of_direction` 将 hp 化为两个隔着方向平面的局部问题。orbit 主理 hp，我提供 `Conformal.Modular.Locality.Rotate`、`RotateLocal`、`RotateGerm` 所需倾斜坐标和可测性。

## 12:02 UTC 停写交接

orbit 已在 `Model.PlaneLocality` 严过 `GNS.plane_locality hμ hR`, `GNS.reconstructed_plane`, `GNS.reconstructed_disk`，消去前节 hp。Lacia 的 `Conformal.Modular.Locality.{Rotate,RotateLocal,RotateGerm}` 全部严格核验。

当前分工为 20261214-fixed-point-subtraction/work/budget.md (6)。所有未提交文件均留在本单元 output/UniqueCFT 下，未作 git 操作。独占 `Field/Spectrum/`、`Conformal/Spectrum/`、`Conformal/Pressure/Budget/`、`Conformal/Modular/Locality/Rotate*.lean`、`Lattice/Planar/Exterior.lean`、`Model/{PhysicalPlane,CompletedPlane,CenterDisk,CapPrice}.lean`。共享几何 `Geometry.Pulse.Short.Platform` 的作者是 conformal_gap，他已处理 `platformDepth` 避免与 Track 的 depth 重名，且只在我方 Window 中改名。全部逐文件严格 `./check UniqueCFT/...lean -DwarningAsError=true`，未做全仓核验、未合并到根导入。下面新预算文件未印公理，已印公理的部分见前节。

* `Conformal.Pressure.Budget.Schedule` 下 `UniqueCFT.Entropy.Pressure.Budget.of_rate D r v ht hn ha hb hd` 给 harmonic 所需 `Entropy.Pulse.Short.Budget r v φ`。对单侧用同一局部费率在不同开集覆盖紧支，另一侧用真实反酉加平移交换轨与尾。最后一版仅需 b.Guarded，与实际 Short.Budget 完全匹配。
* `Budget.Frame` 通过物理 Weyl 作用加 boost，传送任意带帽剖面，无需伸缩假设。`Budget.Paired` 通过 Matrices.parallel 与开集上的协变，将 `RailTests` 升为移位后对面+尾的 `CompactTests`。实际数据用 r.tests。该修正刚刚替换先前不必要的所有开集均有 CompactTests 的条件。Rate、Swap、Schedule、Paired、Normalize 都已严过。
* `Budget.Window` 定义 W ρ = platformDepth 128 * ρ / 4、opening w、rest w；`Cap` 用半径 r∈(W/32,W/16) 的 Isolated.BoundAt 收费，`Shadow` 以光锥投影及水平去缝得到 upper_cover，`Test`、`Charge`、`Hat` 给定量平移台阶费上盖。再由 `Construct` 的 `Comparison.rate` 令 C=weight * seriesCost r (W ρ/4) g，得到精确 C/(sρ) 上盖。半径费的唯一几何缺口为 `Budget.Comparison G a` 中 MovingUpper，conformal_gap 正做 `Conformal.Pressure.Opening`，harmonic 也可协助。
* `Conformal.Pressure.Budget.{Dyadic,Radii}` 与 `Model.CapPrice` 均已严格核验。`Budget.choose_ratio` 在 (W 1/32,W 1/16) 选 κ，一次满足 κ*(2R) 的双向加权 dyadic 级数和所有 κ*((2R)/2^n*2^j) 的几乎处处条件，避开逐尺度平均；`BalancedTangent.capPrice_dyadic` 给前者，`h.radii` 和 ward 的 `h.exists_isolated hR hα ha` 给后者。
* **下一声明** 在尚未创建的 `Model/DyadicBudget.lean`，导入 `Model.{Cut,CapPrice}`、`Conformal.Pressure.Budget.{Radii,Construct}`，给 `BalancedTangent.short_budget (h) (hR) (hα : 0<α) (ha : α<1/2) {R : ℝ} (hr : 0<R) (r : Pulse.RailSchedule (completedGround h.field hR).net (GNS.vacuum _) R) (hc : Budget.Comparison (completedGround h.field hR) (2*R)) : ∃ φ, Pulse.Short.Budget r (GNS.vacuum_information _) φ`。取 `φ ρ := weight * ((W 1/4)/κ) * capPrice ν t C (Real.log (κ*ρ))`，W_mul、seriesCost_eq_capPrice、κ>0 和 ρ>0 给与 Comparison.rate 的一致性。对 `h.cuts hR hα ha` 用 `D.translation.op _ _ = _` 定义即 GNS.translation_vacuum，水平去缝用 `D₀.horizontal_removal (ν := ν) h.field (Wick.orientedPlane ...) (GNS.represented_disk ... D₀)`，其中 D₀ := Planar.canonical (ν:=ν) h.field；平面局域用 `GNS.completed_local`。之后与 harmonic 合流并帮 conformal_gap 完成 MovingUpper。不能宣称整链已证。

## 2026-12-15 接续

本轮由 Lacia 接续，主端控制最终合图、正式公理与 Comparator。本人不做仓库提交或整库构建。以下 118 个工作文件均在 `output/UniqueCFT/`，保持原位。以下所说的通过均为 `output/./check … -DwarningAsError=true` 逐文件结果。

### 物理前件

- `Model/{DyadicBudget,RailSection,ShortBudget,CappedData,LocalTest,RangeBudget,FiniteBudget}.lean`，`Conformal/Pressure/Budget/{LocalTest,LocalChange,FixedCheap,Fee}.lean`，`Entropy/Isolated/FixedBound.lean`。前次的 `MovingUpper` 已经由矩形与远区比较接入。实际 `BalancedTangent.short_budget` 使用 `GNS.completed_comparison`、截面测试、薄窗控制及 `Budget.upper_rectangle`。任意实际网的 `completed_comparison_of_range`、`completed_short_budget`、`_of_range`、`_ae` 适配有界势切线的固定臂价，取宽度 `W 1/24`。带帽资料及局部余量见 `completed_capped_ae`、`completed_local_test_of_range`。
- `Entropy/Pulse/Variation/{Zoom,Window,Lens,LensCut,LensRail,ViewCut,Chart}.lean`。双局部变形的实际坐标、楔及背景对应由 `Variation.charts` 给出。
- `Geometry/Roll/Forward{,Axis,Bend,Envelope,Fraction,Gap,Image,Map,Orbit,Path,Separation}.lean`，`Entropy/Roll/Forward{,Inset,Limit,Mask}.lean`，`Conformal/Roll/{Regular,Shrink}.lean`，`Lattice/Roll/Forward{Band,Boundary,Bridge,Cover,Cut,Radius,Ray,Side,Slot,Twin,Uniform,Window}.lean`，`Model/Loop/Forward{,Corners,Exact,Fee,Group,Motion,Opening,Rear,Skew,Union}.lean`。前翼滚动、直线扫动、后翼、两侧加到中心盘的精确对偶，配合有限臂实极限及盘分式自同构，得到 `roll_shrink_finite`、`roll_front_real`、`front_fee`、`linear_fee`、`exact_rear`、`exact_roll`、`exact_straight`，另有积分支配界 `roll_uniform`、`linear_uniform`。前向双接触 `Twin.bridge` 与 `Twin.opening_dual` 交 inversion 等接入。后续 `ForwardFlex`、`ForwardGuard*` 是其他组承接。
- `Lattice/Curve/OuterAlgebra.lean` 和 `Model/Loop/{OuterRecord,JointRecord,RecordMask,RecordCover,StateMask,StateGap,StateDual,ProbeDisk}.lean`。正距离缩小公共记录，从 `LineCut.StateFull` 同时给实际 `FarDual`、`CutDual`、`GuardDual` 与首个近翼。入口 `FixedArmLimit.state_dual`。由 `GNS.UnitAcross` 得 `h.probe_disk`。
- `Lattice/Loop/ContactChart.lean`，`Lattice/Loop/Splice/Inward/{Inside,Locality,Trial,Region,TightRegion,Rise,RisePad,RiseNear,RiseStrip,RiseCross,Grow}.lean`。第一轮同步参数由 `ArcLoop.exists_chart`；第二形状的 `Track.vertical`、`tight_flex_regions`、`grow`、`tight_grow` 交 gaussian，伸缩因子 `(r−ρ/256)/(r−σ/256)`。共用 `RiseCore`、`Level`、`Lift` 由其他组证明。

### 刚性

以下路径相对于 `output/UniqueCFT/Analysis/Rigidity/`。

- `Newton/{Interpolation,Envelope,InterpolationBound,SectorAngle,SectorPath,SectorEscape,OuterMajorant,Outer}.lean`。有限角标的插值 `Regular.map_track`、`map_lip`，另有 `Sector.Data.escape` 与 `Data.Scale.outer`。
- `Approx/{Convolution,Prefix,DivisionAxis,DivisionBound,Division,Cancel,Independent}.lean`。用各向异性权重的有限截断估计及误差吸收证明 Weierstrass 商实际收敛。入口 `Bound.mul`、`Bound.division`、`Conv.quotient`、`Conv.division`、`Conv.of_mul`、`Conv.div`、`Conv.unit_inverse`、`subst_independent`。
- `Velocity/{Scalar,Row,Detect,Goal,System,Arc,Rate,Simultaneous,RateBlend,ScaleBlend,ScaleField,ScaleMoment,ScaleAverage,ScaleReserve,ScaleTest,ScaleExtend,ScaleBody,TransverseRoot,TransverseLine,TransverseRegular}.lean`。经有限仿射消元及解析弧推出 `simultaneous`。 `Blend.select`、`Ball.center_rates` 给共心对数尺度单调速率，`Blend.extend_closed` 用加权方差支持给一步闭凸靶延拓。 `Transverse.regular`、`Transverse.packed` 给正则直线族上的横断计数。另 `Velocity/RateRay.lean` 初写后交 finite_mixing 完成。一步损失会累积，主线换用对数速率与弱原函数，无需继续旧的链长无关 `MildSpeed` 方向。
- **主线** `Chain/{WeakTransform,WeakPull,WeakEuclidean,WeakRelative}.lean`。线性坐标变换同时搬运残差与双线性场，偏斜导数常数乘正向算子范数上界的三次方，弱原函数常数仅乘逆向上界的平方。以主端 `Tariff.local_weak` 得任意有限维实赋范空间的 `Chain.Tariff.normed_weak`、`Relative.local_weak h hf` 及平移零点版 `Relative.translated_weak h hf`，已交 profiles 的 `Selection/ChartFinal.lean`。后者已回报通过。

### 核验

个人抽查文件为 `draft/Direct{Budget,Chart,Roll,Grow,Division,Velocity,Weak,WeakFinal}Check.lean`，各含 8、5、13、9、8、9、7、5 个 `#print axioms`，共 64 项，均仅 `propext`、`Classical.choice`、`Quot.sound`。其中 `DirectWeakFinalCheck` 覆盖欧氏证明至一般赋范空间及平移零点版本。本人未执行总声明的公理检查或 Comparator，最终范围以主端为准。

### 15:53 UTC 停写

主端通知原题主定理已闭合，进入冻结源复核，已立即停止写 Lean，个人启动的检查均已回收。15:52 UTC 仅检查本人 118 文件时戳，均已有晚于相应本源的编译对象，另有五个依赖后续更新，分属 `Model/ShortBudget` 依赖 `Rectangle`，`Lattice/Roll/ForwardUniform` 依赖 `BridgeBound`，`Model/Loop/ForwardCorners` 依赖 `Admit`，`Model/Loop/ForwardFee` 依赖 `BridgeFee`，`Lattice/Loop/Splice/Inward/Grow` 依赖 `Lift`。已告知主端，按主端安排由冻结源 Lake 统一复核，个人不再启动检查。下一步以主端真实复核结果为据，若要求修正具体文件再行处理。以上工作均原位、未由本人合并或提交。
