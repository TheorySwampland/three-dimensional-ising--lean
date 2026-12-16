# rigidity_gap 交接

## 2026-12-15 13:53 UTC 工作断点

Lacia 继续本端工作。本轮只在本单元增量编译 `output/./check UniqueCFT/<文件>.lean -DwarningAsError=true`，未提交、未全库重编、未作主定理公理或 Comparator 判定。以下路径相对 `output/UniqueCFT/`。旧记录 12:02 待写的 `Conformal/Pressure/Budget/Remote.lean` 已完成并严检，`Budget.Comparison.of_remote` 已交 direct_ising。

* `Entropy/Loop/Anchor/` 24 份，`Selection/Loop/Anchor/Density.lean`，`Lattice/Loop/Anchor/{Fee,Limit,Bound,Radius,Sample,Calibrated}.lean`。全链已严检。主入口 `UniqueCFT.Selection.Loop.exists_calibrated ν P ha hb` 只假设 `P.a<0` 与 `0<P.b`。有限格点两锚盘、方窗吞并、从肩部根到扫时钟的 Jacobian 及可积压差均已实证。出口半径比可低于四分之一，因此后来把 `Bend.interval` 扩为 `Ioo (T/8) (7*T/8)`，`Reserve.le` 改用 `T/8`，相应增量重新严检。经 conformal_gap 许可只改其 `Entropy/Splice/{Compact,TightCover}.lean` 两处常数，已重验。
* `Entropy/Loop/Splice/`、`Selection/Loop/Splice/`、`Lattice/Loop/Splice/{Short,Uniform,Probe}.lean`、`Model/Loop/Splice/{Control,Upper}.lean`。真实上弧未加权绝对压差先乘 β，后按有界密度积分。固定角带选一条 AtRadius 已恢复的有限臂支付统一支配常数。锐界来自 `Splice.Estimate` 双翼，尺度阈值对所有恢复子列统一。早版 `upper_of_splice` 末项是 `SpliceTransfer`，13:52 已转为仅需 `SpliceControl` 以接厚化的真实转移。
* `Selection/Loop/RepairCost.lean` 拆成 lowerPrice、oppositePrice、exitPrice、insidePrice 四项。`Entropy/Repair/Join/{Link,Range,Measurable,Payment,Pressure,Slice,Internal,Half,Arc,Adjacent,Shift,Drop,Bound,Piece,Grid,Cover}.lean`，`Selection/Loop/Join/{Coordinates,Mean,Opposite,Exit,Majorant,Half}.lean`，`Lattice/Repair/Join/{Uniform,Probe}.lean`，`Model/Loop/Join/{Limit,Opposite,Exit,Half,Inside,Repair}.lean`。七个异号读数及八个弧内半段已严检。几何 `Half.Matched` 来自 euclidean、law，角功支付 `referenceCost_small` 来自 twopoint。核心是对弧内根按固定乘子 c 把半弧拆成至多 `⌈512*c⌉₊` 档，移动接点使测量落到 [3β/8,β/2]，在测量端比较 `K∪joint` 与 `joint`，用压力反单调性支付真实单向 deficit。剩下的盘到参考差用已有的 wedge、capMass、tail_cost，须带入实际 Endpoint 和 RetainedLimit。因此另立 `Model/Loop/Stationary.lean`，`EndpointTransfer` 的 shape 比旧 LoopTransfer 额外接两条实际已知的条件，原题及总体输入未改。`AngularInput.endpoint_comparison` 与原比较签名相应。
* `Model/Loop/Join/Repair.lean` 的 `f.shape_of_splice P.kernel d hQ.localRadii hQ.innerSupport ha hr he hw hu hlow hc` 需要 `hu` 为真实短翼控制，`hlow` 是主端负责的原同号下接触双倍率支付，`hc` 已有 `f.physical_collar`。继续把 `EndpointTransfer` 接到真实 `splice_estimate` 与 `contact_difference_limit`。本轮所有新增 Lean 均在共享磁盘中，未改变公共入口。

## 前轮记录

2026-12-15 12:02 UTC。Lacia 已按停写通知停止新任务，没有本代理发起的未收尾进程。工作区保留增量及严格检查产物，未提交。

## 下一声明

最后分工来自 conformal_gap。拟建 `output/UniqueCFT/Conformal/Pressure/Budget/Remote.lean`，名字先与接续者核对，导入同目录 `Comparison`、`Moving`、`Truncate` 与 `UniqueCFT.Geometry.Pulse.Short.AnnularSection`。命名空间 `UniqueCFT.Entropy.Pressure.Budget`。尚未建此文件。所需定理接同伴将给的 `Budget.upper_rectangle`。

```lean
theorem Comparison.of_remote (D : CutData K.system)
    (hr : ∀ {w : ℝ} {g f : Profile}, Remote w g → Small w f →
      Nonempty (UpperRectangle G.vacuum
        (oppositeCut G.net g) (oppositeCut G.net (g+f))
        (G.net.alg (region g ∩ Short.outside w))
        (oppositeCut G.net 0) (oppositeCut G.net f) (G.net.alg (rest w)))) :
    Comparison G a
```

展开 `Comparison`，固定 p 与 f。由 `truncate_platform p` 取 ⟨hs,g,hg,he⟩。由 `W_pos p.room.width` 及高度和支撑的 1/1024、1/256 条件得到 `Small (W ρ) f`。实际测试侧 S 是 `p.F '' (i.lower ∪ tails a L)`，给定 S ⊆ region (p.h+f)，以 f 非负及 region_anti 得 S ⊆ region p.h。再证 S ⊆ Short.outside (W ρ)，用 `p.separate`、`Short.box_closed`、`W_depth` 排除任一 shadow 内的闭矩形点。调用 `moving_of_limit D p.h_continuous hs (fun n => (hg n).continuous) (fun n => (hg n).toRegular.subquadratic) he hf hsmall.bounded hi (fun n => hr (hg n) hsmall)`。同伴另接 `upper_rectangle`，请核对是否已存在及最终签名。

## 已验证的增量

以下路径均相对 `output/UniqueCFT/`。本代理写的 Lean 文件都按 `./check 文件路径 -DwarningAsError=true` 逐文件通过，最近一次通过的是 `Budget/Truncate.lean`。没有在最后全仓重编，也没有声称整个命题已完成。最近一次 `./layer` 通过时共 4575 文件，早于最后 Budget 增量。源码均未合并入提交。

* `Lattice/Report/Collar/` 从真实临界格点得到薄层控制、完整内外记录密度的强收敛及局部性、硬钉后整圈填缝。入口 `Local.exists_local_density` 所在文件 `Local.lean`，`Limit.lean`，`Fill.lean`。真实三维体域的 RN 全识别未单独接，现有有号路线仅需精确格点密度配对，后者已用。
* `Lattice/SignedPivot/` 的 `Approximation.lean` 给无额外输入的 `SignedPivot.finite_readings ν p`，有限正测试的 sinh 预测替换。另 `Row/Potential/Middle/Leg/OrdinaryBox/OrdinaryProfile/OrdinarySector/Applied` 给 ding 的实盒鬼点势、普通源和参考扇区。不要把 `OrdinarySector` 命名为 Reference，层检查会拒绝。旧 `Exhaustion` 条件接口仍需要 EvenGain，仅作备选。
* `Entropy/Pulse/Reversal/` 的 `Gluing`、`Extension`、`Cover` 给整条路径反转、两臂与整管三项拼接、上下紧支弯缝和任意端点的 DiskSeam，`ExtensionPath` 由 law 写。`Conformal/Modular/Table/DiskSeam.lean` 中 `D.disk_seam_of_plane (ν:=ν) hμ e hd C hcy J` 接真实盘半径几乎处处，已由 hankel 的 annular_plane 消去额外分裂假设。仍需实际磁切线的 CutData 等明示前件。
* `Geometry/Sector/Level/` 的 `Basic,Cost,Interval,Grid,Lower,Raise,Staircase,Mesh,Trim,Refine,Envelope,Descent,Value,Majorant,Smooth` 为本代理文件。其他同目录文件归 ding 等同伴。`Level.Laws.value` 给有界 ProfileValue，`Laws.valuation` 对任意同一正有限高度带的上半连续轮廓成立。单格价格取内缩闭格上确界，抬升背景和总和消去误差，未构造二维测度。`split_of_continuous` 用 Lipschitz 上盖把连续分离加法延到上半连续。实际 Laws 与无界二次轮廓恢复分别由 geometry_gap、scale 等负责。
* `Conformal/Pressure/Budget/` 的 `Padding,Squeeze,Strong,Capture,Moving,Minorant,Truncate` 为本代理文件。带权收敛经公共二次抬升和两向小抛物线夹逼得到保持真空的强趋恒同酉共轭，随后任意紧集可捕获。`truncate_platform` 以正负两份单边截断给真实远端近似。

## 研究记录

`research-atlas-cache/problem/0013-three-dimensional-ising-limit/attempt/20261215-unique-cft/work/rigidity*.md` 的入口为 `rigidity.md`。尤其 `rigidity-transfer.md`、`rigidity-seam.md`、`rigidity-finite.md`、`rigidity-aperture.md`、`rigidity-level.md` 对应上述实做到的步骤。此前解析弧和 Ward 的无漂移推导仍属条件性纸面候选。

## 2026-12-15 14:00 UTC 增量

* 已将旧的 `SpliceTransfer` 前件改为仅使用 `SpliceControl`，后者是对完整恢复子列统一的小翼 exchange 控制。已重验 `Model/Loop/Splice/{Control,Upper}.lean` 及 `Model/Loop/Join/`，含 13:54 最新 `Endpoint.lean` 定理 `EndpointTransfer.of_windows d hQ ha hw hu hlow`。滚动与接触已接入实际证明，只余 gaussian 的 `FixedArmLimit.splice_estimate h hα he` 和主端的下接触 `EndpointTransfer.Lower`。预期 `EndpointTransfer.of_lower` 可把 `hu` 直接填成 `fun h ε he => h.splice_estimate P.kernel he`。角档支付用现有测试，不需要薄扫余量。
* 应主端要求协助 euclidean 的 Inward 两个小域精确性。新写 `Lattice/Loop/Splice/Inward/{Contract,Fill}.lean` 已严检。`Model/Loop/Splice/Inward/Center.lean` 的复验在等队列。真实长翼转移由其余对接者继续。

## 2026-12-15 14:08 UTC 增量

* `Model/Loop/Splice/Inward/Center.lean` 的 `FixedArmLimit.inward_center` 已严检完成。gaussian 已给出实际小翼估计，`Model/Loop/Join/Physical.lean` 的 `EndpointTransfer.of_lower d hQ ha hw hlow` 已严检成功，hlow 由主端负责。保留 `Q.Tight`。
* 应主端要求接强解析图到有限环 Taylor 导数。`Analysis/Normal/{JetCompose,JetLimit,RealJet}.lean`、`Lattice/Report/Polymer/Jet.lean` 已严检，提供同一个超滤子上复解析极限各阶实方向导数及聚合物估计。正接 `Lattice/Report/Arc/Jet.lean` 与 `Model/Report/JetChart.lean`。classification 接试算差的逐阶估计 `Fit.jet_gap`，reflection 接径向投影的有限环公式。

## 2026-12-15 14:34 UTC 增量

* `Model/Report/{JetChart,PolymerJet,PolymerAccess,JetExistence,JetRotation}.lean` 均已严检，`JetChart.faithful` 增补后重验链包括 landing 的 `PolymerActual`。入口 `Polymer.jet_charts P` 在 landing 的 `PolymerActual.lean`，由我方 `jet_charts_of_fitted` 与其 `fitted` 组成。`M.coordinate_rotated' b q hq hr h l z` 支持非旋转不变的方向。
* 本端 `Lattice/Report/Projection/ReadPull.lean`、`Lattice/Report/Arc/{Jet,TaylorCompose,TaylorMap,TaylorRows,TaylorValue,TaylorAction,TaylorDirection,TaylorVectorProduct,TaylorApply,TaylorIdentity,TaylorChain,TaylorTangent,TaylorTransport,CenterPoint}.lean`、`Analysis/Rigidity/SegmentDivision.lean` 已严检。含所有 Banach 解析合成、连续线性评价乘积、有限环导数链及在中心漂移为零时的实际不动点。14:23 的短暂文件重名已经修复，law 原 `TaylorLeibniz` 和 `TaylorDot`、本端独立 `TaylorVectorProduct` 和 `TaylorApply` 全部重验成功。保留 law 的原标量文件不动。
* 正核验 `Lattice/Report/Arc/{CenterJacobian,TaylorNatural}.lean`，其余物理端由 classification、reflection、excursion 等接。inversion 负责从有限环读出得 QuotientTest，law 负责 EntryPairing 及标量导数，hankel 负责截断局部环。

## 2026-12-15 14:39 UTC 增量

* `Lattice/Report/Arc/{CenterJacobian,TaylorNatural,CenterTransport}.lean` 皆已严格增量复验。通用入口 `M.arc_jacobian b z hz hT y`，未消漂移时亦有 `DT(J y) - J y = i(Df y)`，并含降阶、导数和实部。已交由 inversion 对接最终实图。
* 现协助 conformal_gap、ding 做能级 3 的对称投影与传播残差。文件 `Model/Report/Null/{PairMarker,PairMotion}.lean` 在核验。前者是有限环 J、C 的残值及幂零修正、C 的可逆性，后者是实际能量标记的对称子空间保持及传递等式。ding 另负责有限群平均。

## 2026-12-15 14:56 UTC 增量

* `Model/Report/Null/{PairMarker,PairMotion,PairFamily,PairLower,PairProjection,PairCompatible,ManyProjection}.lean` 以及 `Lattice/Report/Null/LowerBase.lean` 已严过。J 是原 m.M 在 levelInclude 上的合成，C 是能级三对称层上的可逆传播，归一化后与 1 的差为 b.order 阶幂零。投影接口 `F.pairSection_project d G hm x`、`F.pairTransfer_project d G hc x`、`F.scalarStep_project d G hc x`、`F.pair_project d G hm hc S hu hℓ hℓ' hH hH' u v` 与 `F.many_project`。此处 G 由 ding 的 `LevelFamily.lower` 给出；降阶平方与实投影由其他端消费。
* `Lattice/Report/Profile/{Marked,MarkedScheme}.lean` 已严过，真实 K 为 `Profile.markedKernel ι ℓ F.pairSection F.pairTransfer n`，作用在有限系数代数的多点函数。`Model/Report/Null/PairMany.lean` 接实际 `F.pair_many`、`F.pair_joint`、`F.pair_scalar`，正排队。variation、inversion、landing、ward、central 等在对接上层。另有 ding 的 ManyScheme 和 finite_mixing 的严格对称平均组合，均独立文件。

## 2026-12-15 14:59 UTC 增量

* `Model/Report/Null/PairMany.lean` 的最新源码已二次独立复检通过。F.pair_many、F.pair_joint、F.pair_scalar 均直接以真实层族及同一个 stationary mean 为输入。上层调用者已通知，后续由 inversion、variation、landing 继续 Ward.Ascent 链。此刻本端无待回收命令。

## 2026-12-15 15:23 UTC 增量

* 主端提出高维收缩所需的有限点对数导数逼近。`Analysis/Rigidity/Velocity/{PowerGrid,PowerRatio,PowerChart,PowerAngles,PowerEstimate,PowerScale,PowerAnchor,PowerStage}.lean` 均已 `-DwarningAsError=true` 严检。`Power.prescribed_ball` 给任意固定点数的速度，所有非零弦的截断对数比与截断伸展率比相差 ≤ε。用一条外半径弦归一化得 `Power.anchored`。`Power.matched_stage (ι:=ι) κ hF hz hn hT hε k` 给先选 T≥1、ε>0、初始有限 ι、任意 k 轮逐次加入有限 κ 后存在统一 C 和外半径 R。任意 0<r≤R 在闭球 0 (r/2) 中各点均有扩张速度，后加点保前序速度。各弦与原点弦满足 ‖ΔV‖≤C‖Δx‖、⟪Δx,ΔV⟫≥(1−ε)‖Δx‖²，log‖Δx‖/log r≤T−2ε 时，ΔV 与该比值乘 Δx 相差 ≤2ε‖Δx‖。
* euclidean 已将未归一化版本另给 `Velocity/{PowerExtension,PrescribedLinear,PrescribedExtension}.lean`。这些有限点结果不能直接变成全体点对的对数伸展率约束，直线细分即可矛盾。全局需借更弱的单向条件。主端与其他各组正研究 Circuit 有效分解。无待回收命令。

## 2026-12-15 15:33 UTC 增量

* 主端的解析 ψ 对数导数方案已成功越过所有相对微尺度。本端 `Analysis/Rigidity/Velocity/{LogDual,LogClosed,LogLift,LogTangent}.lean` 全部严格单文件过检。`LogBound.tangent_closed E ι f hf` 对任意实有限维赋范空间、有限函数族中的各函数在 0 实解析，给 ∃ C≥1, ∀ᶠ x, ∃ v, ∀ i, |Dfᵢ(x)v−fᵢ(x)log|fᵢ(x)||≤C|fᵢ(x)|。核心先用主端 `LogGradient`、reflection `LogDerivative`（ψ 清分母后解析）、profiles `LogBound`（梯度指数与正剖面最大值）给所有单位湮灭子的解析对数和一致有界；欧氏正交投影得原始速度；统一加入 f_i+t 和 t 两类探针，t→0 时借紧误差盒和 Df(x) 有限维闭值域，得到全部退化坐标上精确零导数。
* 后续 reflection 接 `LogSample`，profiles 接 `LogShell`，scale 接 `Circuit.Fits`，euclidean 接多轮 Helly。当前速度率为 −log d，无界，需要分别汇合到壳、角度、正向代价比较。无待回收命令。

## 2026-12-15 15:51 UTC 增量

* 高维速度主线改用 Grove。`Analysis/Rigidity/Velocity/{GroveMotion,GroveScalarMotion,GroveVectorMotion}.lean` 已严格增量过检。`Grove.motion_of_sample H hs` 在固定有限样本上保留任意半空间族 H，以原速度减去对数位移再作实轴上的 Lipschitz 选择，获得任意大小树叶族的统一运动。`Grove.motion hF hz hn` 和 `Grove.vector_motion hf hz hη` 分别落实单标量条件与带 Df 上盖的向量条件。`GroveVectorField.lean` 由 classification 使用后者给正双端速度，landing `Chain/TariffVelocity.lean` 继而消费。
* `Analysis/Rigidity/Velocity/{GroveAnchor,ProjectFieldZero,GroveVectorZero}.lean` 严检。`Grove.located_exact`、`located_zero`、`located_radial` 复用 euclidean 的 `GroveLocated`。`Pass.field_zero` 在参数为零时取极限速度。强化版 `Grove.vector_field_zero hf hz η ε hη he` 一并给速度 U(0)=0、全闭球 ‖U x−frequency x • x‖≤D‖x‖、外端径向性、Df 上盖、对数能量下界及任一端非零残差时的割线下界。可按实际消费者需求选择，正双端方案已独立接入主线。
* 当前磁盘已有 `Selection/ChartFinal.lean` 与 `Model/UniqueLimit.lean` 的无前件装配，主端负责最终声明和 Comparator。仅本端所列文件逐个增量核验过，无全量构建、公理或 Comparator 结论。无待回收命令。所有本端新文件和缓存原位保留，无提交或发布。
