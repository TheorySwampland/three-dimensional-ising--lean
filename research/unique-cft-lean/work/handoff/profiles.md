# profiles 交接

更新于 2026-12-15 12:02 UTC。工作根目录为 [output](../../output)。下列已完成入口逐文件增量编译，末节注明唯一尚未复检的文件。整体进度见 [共形观测路线](../OBSERVATION.md)。

## 模块入口

* [Field/ProfileLimit](../../output/UniqueCFT/Field/ProfileLimit.lean) 与 [Model/OrbitReading](../../output/UniqueCFT/Model/OrbitReading.lean) 以 Hermite 坐标区分场律，在紧轨道上识别聚点，给出偶矩与余弦读数的唯一性判据。[OrbitFixed](../../output/UniqueCFT/Model/OrbitFixed.lean) 处理固定切线处的有限平移。
* [Analysis/SecondDifference](../../output/UniqueCFT/Analysis/SecondDifference.lean) 的 `tendsto_diffLaplacian_pair` 和 `tendsto_diffLaplacian_kernel` 处理混合中心差分及调和核。
* [Lattice/Cluster/MonotoneComparison](../../output/UniqueCFT/Lattice/Cluster/MonotoneComparison.lean) 给有限 FK 区域扩大与分别接线的单调性及接线自旋对等式。[MonotoneEndpoint](../../output/UniqueCFT/Lattice/Cluster/MonotoneEndpoint.lean) 给端点扩大及单点等式。逐键等式由 undertaking 提供。
* [Observation/Collision/Bound](../../output/UniqueCFT/Observation/Collision/Bound.lean) 以四个局部预测推出七类分支的统一导数上界。[Lattice/Collision/Channel](../../output/UniqueCFT/Lattice/Collision/Channel.lean) 把它们落实到实际有限格。参考核选有限自由均值的反对称部分，利用中点反射和偶相对混合控制误差。对任意分离阈值先由 `Regime.covers_exists` 选择有限层数，再细化网格。
* [Lattice/Collision/Bound](../../output/UniqueCFT/Lattice/Collision/Bound.lean) 的 `Experiment.moment_bound` 与 `Experiment.derivative_bound` 给出全域剂量版。单片路径请用 [LocalParameter](../../output/UniqueCFT/Lattice/Collision/LocalParameter.lean) 的 `local_parameter_exists` 和 [Local](../../output/UniqueCFT/Lattice/Collision/Local.lean) 的 `Parameter.derivative_bound`，它们允许远处有更大的剂量。局部输入由 scale 的 `LocalWindows` 和 conformal_gap 的 Probe 接入。
* [Lattice/Collision/Modulus](../../output/UniqueCFT/Lattice/Collision/Modulus.lean) 的 `modulus_exists` 给固定阶、固定正内缩的点态界与连续模，误差为两个格距。`LocalLaw.exterior` 处理外部后验，[ModulusField](../../output/UniqueCFT/Lattice/Collision/ModulusField.lean) 处理任意实外场。
* [Conformal/Deformation/CoverQuiet](../../output/UniqueCFT/Conformal/Deformation/CoverQuiet.lean) 给逐格有限盒覆盖与阵列零延拓。[Cell](../../output/UniqueCFT/Conformal/Deformation/Cell.lean) 将格胞自旋和转为 `Probe.profile`，精确因子 `cellScale` 的平方是 `Spin.doseFactor`。

## 验证与下一步

从 output 运行 `./check UniqueCFT/Lattice/Collision/LocalParameter.lean -DwarningAsError=true` 等单文件检查。2026-12-15 09:54 在临时 draft 合并导入 LocalParameter、ModulusField、CoverQuiet、Cell，复查参数存在性、导数两版、模数、外场、有限盒与端点公式共九个入口，`#print axioms` 仅列出 propext、Classical.choice、Quot.sound。无占位，未提交，整体 Lake 构建及 Comparator 验证由主会话统一处理。

[PathInputMoment](../../output/UniqueCFT/Conformal/Deformation/PathInputMoment.lean) 的 `SpatialPath.input_bound` 已严检并核验公理，接真实输入自身的归一化报告。先前 PathInput 同名覆盖已解决。

## 脉冲与圆帽

* [RowTests](../../output/UniqueCFT/Entropy/Pulse/RowTests.lean)、[RowFamily](../../output/UniqueCFT/Entropy/Pulse/RowFamily.lean) 用 `q.Tests`、`q.pulseRow_of_tests`、`q.vanishing_of_tests` 等承接运动、反射和内逼近。只需要实际臂的 `CompactTests`，不要恢复任意有界开放域可逼近的假设。Geometry/Pulse 下 Frame、Arm、Envelope、Inside 及 Entropy/Pulse 下 Trajectory、Run、PathArm、RailProfile、Guarded、Segment、Exterior 是对应几何与整词框架。
* [Model/Capped](../../output/UniqueCFT/Model/Capped.lean) 已于 11:59 UTC 严检。`BalancedTangent.tube_duality_ae h hR hα ha f hf` 对任意可数单调网格族给几乎每个半径上全部速度与全部平直终点词的管域对偶，仍取 `RailSchedule` 和 `RailMotion` 为输入。实际需 `0 < α` 和 `α < 1/2`。结论尚未接入 reflection 的 Model.Rows 总装。
* [NotchPhysical](../../output/UniqueCFT/Conformal/Pressure/NotchPhysical.lean)、NotchTube、NotchTransfer、NotchRegular、NotchRadius 接平面记录与物理开口。Geometry/Pulse 下 Layer*、Notch*、SliceUnion、SliceTilt、TailSlice、TailContact、Capped* 以及 Entropy/Pulse 下 Capped*、Notch*、FlatDual、FlatTube、TailSeam、Terrace 支持层间转移，均已单文件严检。单区间矩形开口可向内多挖一段，靠同一旧图上的闭投影分离得到新管域覆盖。层间唯需抬升一块，反向由反射和保真空平移处理。实际对偶只排除可数个半径。
* [Isolated/Delete](../../output/UniqueCFT/Entropy/Isolated/Delete.lean) 单色有限矩阵历史删除已严检。后续主路线改用格点子模性。[LatticeScale](../../output/UniqueCFT/Entropy/Isolated/LatticeScale.lean) 的 `eraseCost_magnify_bound` 及 LatticeDelete、LatticeMerge、LatticeCap 均已严检，已交 ward、sweep、undertaking 并进入 Model.Isolated。
* 本轮上述模块均由 output 下 `./check 路径 -DwarningAsError=true` 增量检查。仅 PathInputMoment 和上段旧工作做过独立公理检查。新脉冲链未做整仓、公理和 Comparator 复查。文件均在共享工作区，未提交、未合并，未运行整包构建。没有 Lacia 的后台进程。

## 立即续接

* 唯一未复检文件为 [RailParity](../../output/UniqueCFT/Conformal/Spectrum/RailParity.lean)。上一轮严检仅第 117 行 `<;> ring` 触发 unusedTactic，已按提示将 ring 换到下一行，停止时未重跑。先在 output 运行 `./check UniqueCFT/Conformal/Spectrum/RailParity.lean -DwarningAsError=true`。该文件直接由 Schwinger 分布全正交不变性和同一 Wightman 重构的 Wick 唯一性给出垂直空间反射，无需增加 Wightman 宇称公理。
* 下一声明是 `UniqueCFT.GNS.completed_rail_motion hμ hR r : Entropy.Pulse.RailMotion (completedGround hμ hR).net (GNS.vacuum R) r`，预计写 Model/RailMotion.lean。reflection 正等此入口，尚未创建。先在 Conformal/Spectrum/RailAction.lean 仿 RotationAction，取 `Edge.signed Edge.spaceSign` 的逆预合成实测试，用 `RailParity.wightman hR` 证明 family.Preserves，再由 Wick.total_words 和 Edge.Relabel.localAlg 构造保真空幺正。实坐标为 t 不变、x₁ 反号、x₂ 不变，Diamond.nullFrame 中即 `railFrame 0`。再由 Completion.conjugate_net 和 `railEquiv 0` 提升到 completedGround，最后左乘 `Modular.Table.translation (Diamond.wedgeTranslation R) (r,0,r)`，由 `GNS.translation_vacuum` 和 `Modular.Table.translate_eq (completed_covariant hμ hR)` 得到 `railFrame r`。
* 未完成整个唯一 CFT 证明，不可把以上几何终点作无条件唯一性使用。所有未提交文件请主会话合并。按 Owner 余量要求立即停工。

## 新一棒 profiles，2026-12-15 12:36 UTC

上面的 12:02 停写已由 Owner 授权解除。以下均为本单元 output/UniqueCFT 下未提交的逐文件增量。严格使用 output/./check 路径 -DwarningAsError=true，不改题面、上游或聚合入口，不做整库核验。主端已复检 RailParity。我接续严过下列各文件。

* Conformal/Spectrum/RailAction.lean、Model/RailMotion.lean 用实际 Schwinger 全正交不变性与 Wick 唯一性给出实词的空间反射、局域代数的反射作用，再以平移和完成网的相对局域性搬到任意轨道。GNS.completed_rail_motion hμ hR r 不需要伸缩或额外反射公理。
* Entropy/Pulse/Variation/{Shape,Outside,Translate,Endpoint,Replace,Index,Rail,Rejoin,Family}.lean。标记段由本地有号形状 f 表示，f true 是上边，f false 是下边的负值。原词与替换词在标记段外完全相同，在标记段内以横移 offset 与仿射剪切 shear 变换。Index s p q 取两词之一的逐点外扩，中段内紧改动。两放法用同一族。由 Rejoins 给出 deformation、placement。真实 rejoin 见 law 的 Physical。
* Entropy/Pulse/Variation/{Step,Four,Lift,Panel}.lean 与 Conformal/Pressure/Variation/Changes.lean。通过共同较小形状分解为四个单侧有向改变。单变形的板层先在有限段外截为常数再恢复仿射尾，每级从下逼近，用 ssa、ding 的无上冲公共栈及 reflection 的 SidePrices 做两端误差传递。有 changes C hd ho 和 stages_of_openings (d := d) C hd ho hs，核心输入为实际 SidePrices、Openings 和 Segments。
* Entropy/Pulse/Variation/{InsideChannel,Screen,Paired}.lean 与 Conformal/Pressure/Variation/Narrow.lean。供实际放法的两臂和中段均在同一通道、中段与两臂及尾类空。任意下轨由同一 lens 送至上轨。给定两份具有同一选宽的实际矩形分解即可用 narrow_of_paired 做最小平台匹配。
* Model/PlaneSplit.lean、Model/StageRows.lean 已严过。GNS.completed_local_split、completed_thick_dual 从同一实际子列完成网给局域 I 型分裂与厚对偶。GNS.stage_rows_of_narrow hμ hR hc ht 余双放法的窄矩形匹配，hc 是真实 IsolatedCost，ht 是 ThinRange。真实分解由 law、ding、conformal_gap 等负责。下一步待 Conformal/Pressure/Variation/Pairing.lean 的 paired 就绪，检查 draft/ProfilesCompletedRows.lean.in，以 Model/CompletedRows.lean 给 GNS.completed_stage_rows hμ hR hc ht r，随后 reflection 接 TrialRows。本节各项没有另做公理审计，依主端联合结果为准。

### 物理试验行合流

12:42 UTC 增量严过 Model/CompletedRows.lean，较早的 Model/StageRows.lean 已将入口名换成 GNS.stage_rows_of_narrow，其上游由 law 的 openings_of_narrow 供给。新增且严过 Model/PlaneSplit.lean、Entropy/Pulse/Variation/{InsideChannel,Screen,Paired}.lean、Conformal/Pressure/Variation/Narrow.lean。最终入口 GNS.completed_stage_rows hμ hR hc ht r 仅用 IsolatedCost 和 ThinRange，任意半径 r 无例外，StageRows 的定义内仍要求每份具体词表的平直费用、盘缝和圆帽等条件。reflection 在 Model/TrialRows.lean 已给 physical_stages ν p 并对接平衡切线；至此主端可从真实取样消去 GNS.TrialRows。旧草稿 draft/ProfilesCompletedRows.lean.in 已被正式文件替代，勿用它回写。无整库审计。

12:45 UTC 主端另分派 Analysis/Quadrature/ 的三维周期求积。Period、Average、Line、Cube、Limit 均严过，供 Rigidity.Quadrature.AlongAxes.exists_average，实 Banach 值且任意格点平移，误差至多 3 M/N⁴。下一步接 orbit 的局部平移表示和 central 的实自伴收缩半群正则性。参考 20261215-unique-cft/work/rigidity-spectrum.md 式 (3)–(4)。

### 球面正则与内凹二轮

12:56 UTC Analysis/Quadrature/Local.lean 的 alongAxes_of_local 已严过，实 Banach 值局部读数用同一有界算子族的 C⁴ 正则性给逐坐标四阶导数界。Analysis/Semigroup/{Slope,Increment,Differentiable,Smooth}.lean 以及 Conformal/Radial/Regularity.lean 已各自严过，从自伴收缩、正时间半群关系，以二次型差分单调、混合增量分解和双侧积分平均得到算子范数光滑性，无需紧谱假设。Radial.S_contDiffOn hμ hcf 和 S_contDiffAt hμ hcf ht 是实际径向四阶入口，S_contDiffOn_nat hμ hcf n 给任意自然阶。orbit 和 central 已收到。

13:08 UTC 增量严过 Lattice/Loop/ContactReverse{Region,Collar,Wall,Boundary,End,Gate,}.lean 与 Lattice/Curve/Regular.lean，主入口 ArcLoop.inner_bridge hL hρ hs hr ht ha o。原取内凹口反向后用完整支持的开外域及两圆盘，保留两圈附近的薄多边形，界面上界、双倍横截护片和所有所需的分段曲线均验证，成本 portPrice r，统一半径满足 0<r 和 200*r≤ρ。另给 ArcLoop.inner_regular s ha o had，其中 s : Reverse.Size L ρ r，had 是 gaussian 需要的 Gate 混合精确对偶前提，另一路粗界 inner_bridge 不依赖该前提。scale、ward、finite_mixing、gaussian、direct_ising 均已收接口。本节没有整库审计或 Comparator。接下来由主端分配协助 compact_orbit 的 Lift.Mixed 唯一性。

### 编码、真实相邻层与紧翼

13:14 UTC Lattice/Report/Lift/{Encoded,Transport,GainLimit}.lean 已严过，由 Mixed 的有限表收敛推出编码唯一性。Mixed.tendsto_radial h w a 给 Banach 规范收敛到 encoded P μ K w a。Mixed.gain_limit hm n 不需额外 Local 或 n 正，分全零与非零处理。13:30 UTC 同目录 {CoarseTest,Expansion,After,Successor}.lean 严过，Mixed.after h w hs hn hy hu 给实际跟随后测量变换后的混合收敛。Sound.adjacent h hk、Sound.successor h hk stable、Sound.encoded_step h hk B、Sound.encoded_fixed h hk stable B 给两端真实仪器和离散 BlockMap 图上关系，已交 compact_orbit 和 hankel。

13:31 UTC 内凹紧翼续写均严格增量通过。Lattice/Loop/ContactReverseInset.lean 及 Model/Loop/ContactReverse.lean 的 ArcLoop.Reverse.regular_unions 给二轮小盘与两矩形翼的 RegularUnions。原第一轮大翼全并没有共同收缩中心。新增 Lattice/Loop/ContactTight{,Boundary,Shape,Inset,Gate}.lean、Model/Loop/ContactTight.lean，使用线性松弛的双圆外条件定义 tightPiece，角点处松弛为零，得到四组合的共同收缩中心、边界及 tight_regular_unions。scale 接第一轮 Gate 的替换。Lattice/Loop/ContactOpening.lean 及 Model/Loop/GateWindow.lean 供两轮的几何窗口和打开处差集估计。下一步加二轮 smoothGate 使孔与区域条件精确对偶，目标为 Gate.OpeningDual。此前旧入口 tightGate 可以给一般 RegularBridge，尚未给 Gate.Conditions。所有条目均为本地未提交，未另做公理或 Comparator 审计。

### 内凹二轮实际闭合

13:48 UTC 结论 Model/Loop/ContactSmooth.lean 的 ArcLoop.tight_admitted h ha hL hρ hs m o 已严过。给 h : FixedArmLimit、正轴几乎处处允许半径 ha、内圈 L ∈ Icc (1/8) 12、0<ρ、200ρ≤1/32，即有 tightPiece 两翼及 innerBase 的 Curve.RegularBridge allowed (Gate.Admitted ...)；此处所有两轮中第二轮的纯量子和混合精确对偶已消去，第一轮由 scale 调用本结论。旧 tightGate 与 smoothGate 仍是有条件的中间入口，真正使用的族是 Reverse.Size.family，在区间 ρ/400 到 ρ/380 内取小盘半径 u，选取阈值 5u/4 与 ρ/240，以 (4ρ+u)⁻¹ 绕内凹口中点施行微相似。所有有限状态的闭包严格套入下一状态的内域，进而可排除可数坏参数选取统一合法保护片。所用文件为 Lattice/Loop/ContactSmooth{Room,Boundary,Inset,Gate,Flex,Move,Support,State}.lean，Model/Loop/ContactSmooth{Opening,Trial,}.lean，均分文件严过。为得到任意收缩的内障碍几何，ContactTightInset.lean 抽出 shape_move，保留原签名，已严过。未做联合审计。随后受 twopoint 请求，接 Lattice/Loop/Splice/Grow.lean。

### 外翼与格点对称

14:04 UTC。Lattice/Loop/Splice/{Closing,Grow}.lean 给外翼 Wall.grow 的状态比较，Lattice/Loop/Splice/Inward/Level.lean 给内翼 Track.level_shift 和 Track.strict_level 的轴向误差与两个层位的严格比较。三文件按单文件警告提升严检，已交 twopoint 和 direct_ising。

Lattice/Report/Spatial/{Bump,Cube,CubeSpin,CubeAction,CubeAxes}.lean 单文件严过。Cube 是三个坐标的全带符号置换群，Cube.card=48，Cube.action 含 inversion。局部自旋积分对称性由中心自由边界有限盒的全配置重编号、最近邻权重恒等和盒极限推出。Cube.action.exists_unit hr、Cube.action.exists_test 提供对称单位 bump 和小于半径 1/2 的对称归一化测试。使用轨道和再除正积分，毋需假定任选 ContDiffBump 对坐标置换不变。ding 对接协议并在修复 Spatial.Motion 对 Conformal 的反向导入后复查 Bump、Cube。其余按当前 olean 逐个通过，未做联合公理和 Comparator 核验，均本地未提交。正在接 Model/Report/Spatial/{Reflection,Generators}.lean 的 Householder 对应式。

14:25 UTC 补记。Model/Report/Spatial/{Reflection,Generators,Relabel}.lean 及 Lattice/Report/Null/{RelabelMass,RelabelSpin}.lean 单文件严过。六个空间生成元与 Householder 反射相同，Λ 上能级反射的实现场由 Cube.axisReflection_level、Cube.exchange_level 给出。MenuAction.code_symmetric q R hs g 证明所有真实物理编码状态在空间置换下读数差不变，Protocol.spin_symmetric P h 处理闭包 P.states 任一元素的读数差自旋对称，两者适用于基准字母会变化的情形。Bump、Cube 在 Spatial.Motion 去除反向导入后由 ding 复查，CubeSpin、CubeAction 由 Lacia 复查。闭包和实态介入有限环的后续由 compact_orbit 等端接。
 
Analysis/Rigidity/Newton/Nearest{Radial,Power,Bound,}.lean 及 Finite.lean 已单文件严过，交 harmonic、undertaking。Pattern.targets 用共同幂代换、同时定阶和最小角距给短路径或短半径。Targets.radial 吸收 r^n 并将短路指数变为 α/(n+1)，finite_order 由一元解析延拓和区间紧性给统一最高阶。
 
Model/Report/Null/LevelFixed.lean 的 levelProject、levelInclude、levelProject_include、levelProject_commute、levelInclude_fixed 接旋转对称和自旋偶子空间在有限环下的正交投影。AnnulusAction.lean 通过 Householder 的行列式证明体积不变并与壳积分交换。两文件单文件严过，交 variation。LevelAnnulus.lean 的有限环壳积分正在排查类型类消耗。分类组另需 Lattice/Report/Spatial/{Cells,Orbit}.lean 的 MenuAction.orbit_symmetric 证明实际起自目标的微观轨道继承全体空间对称。上述新增均未做联合审计，均本地未提交。

### 对称层与有限环

14:55 UTC。下述文件均为本工作单元内新增未提交，已按单文件警告提升检查，未做整包、公理或 Comparator 核验。

* Lattice/Report/Spatial/{Cells,Orbit}.lean 用真实临界态自旋对称性，从目标表初值开始，对称传至奇数倍格点块的任意实际迭代。MenuAction.orbit_symmetric O ho hi j w a g 已交 classification。早先的初值与归一化作用对任意 p 成立，因为归一化分母与样本无关。
* Lattice/Report/Spatial/{LayerPull,LayerBracket,LayerMean}.lean 与 Model/Report/Projection/SymmetricLayer.lean，配合 finite_mixing 的 LayerNorm，给 Projection.symmetric_layers v hl he G hg。对每一层按实际立方群平均且在读数中重置原点字母，保持自旋偶、支撑半径和原指数率，交 central 等。Lattice/Report/Arc/{RatioRelabel,RatioMean}.lean 的 hV.average M hs hg 给任意有限环比率的严格自旋与空间不变密度，交 reflection、finite_mixing。
* Model/Report/Null/{LevelAnnulus,RadialCut}.lean 与 Model/Report/Profile/FrameMotion.lean 已严过，给有限环壳积分投影固定。前者用 shell 和 shellContinuous 包装相同的 Arc.inducedGroup 及 inducedSpace，避免实例化开销。Frame.annulus_fixed 在真实 Frame 上无额外范数。
* Analysis/Rigidity/Profile/{Covariant,CovariantPair}.lean、Lattice/Report/Profile/Relabel.lean、Model/Report/Spatial/Kernel.lean、Model/Report/Profile/FrameGenerators.lean 严过。Scheme.covariant 用网格角点的精确反射、再用非零处连续性，规避取整在负坐标时错开一格。若两个输入槽的标记严格固定，Frame.marked_shell 可直接用。
* 实际 LevelFamily 的 M 只模不可见子空间等变。使用 ding 的 Marker.equivariant_M_mod，Model/Report/Profile/FrameSection.lean 已严过 F.generator_section、F.pairSection_generator，交 ding。Analysis/Rigidity/Profile/{CovariantError,CovariantSlots}.lean 已严过，允许任意阶快速衰减的误差，先以分离点的标量估计控制有限维双线性算子，再经 Scheme.covariant_mod 传入核。Lattice/Report/Profile/RelabelLimit.lean 与 Model/Report/Profile/FrameSymmetry.lean 已在同一输入输出层版本严过，现在正加强为不同的输出层。下一项 Model/Report/Profile/FrameShell.lean 的 critical_motion（任意输出层）、critical_shell（能量三）和 FrameEven.lean 的 critical_even（能量二）。与 variation、landing、excursion 对接。

15:00 UTC。Lattice/Report/Profile/RelabelLimit.lean 及 Model/Report/Profile/{FrameSymmetry,FrameShell,FrameEven}.lean 现包含不同输入输出能级的最终版本，均已按单文件警告提升通过。Frame.critical_motion 由真实双输入标记、奇数块及有限环转移得到任意输出能级 d 在自旋和立方群每个生成元下的完整核等变，承认代表仅在不可见子空间之外相同。Frame.critical_shell 用能量三的两枚固定输入推出实际壳积分投影固定，供 landing、variation、excursion。Frame.critical_even_le 用能量二及以下的自旋偶性推出反演等变，再由三轴反射给出位移偶，供 excursion 的 Contact。当前本端无待修文件，以上工作均在共享目录未提交，未做联合审计。后续以主端任务为先。

### 解析速度与全尺度对数率

15:36 UTC。以下本端新增文件均在 Analysis/Rigidity/Velocity/ 下，按各文件警告提升增量严过，均留在共享目录未提交，无整包、公理或 Comparator 核验。

* SupportMean{Shift,Kernel,}.lean 提供 support_mean_speed。若支撑函数在参数 t→s 位移 ‖y−x‖/(16C(‖x‖+‖y‖)) 后能增加 ‖y−x‖²，则离散网格有限平均可消去参数位移，给任意长度 Chain.Speed。未给实际核族。
* Project{Run,Group,Tube,Sample}.lean 对任意多次投影、共同锚点、置换与软切换给误差估计。Pass.run_estimate 保留切换实际总费，Pass.samples_change 对同壳共享平移的测试球给任意两种投影顺序之间的混合损失，Pass.samples_center 给末锚点误差。尚无统一的投影计划。landing 已在下游给出能量及消差。
* LogAscent.lean、LogBound.lean 是全尺度对数率的关键极值估计。在解析正区域 ψ>0 且 ‖DG‖≤B(1+|log ψ|)，并有 ψ 的统一局部梯度下界 cψ^θ，θ<1 时，LogBound.bound 从紧集给 |G| 全局有界。在 ψ≥ψ(x)>0 上最大化 |G|+ψ^((1−θ)/2)，小正 ψ 时第一阶向上位移使目标严格增加，故最大点所在的 ψ 有固定正下界。主端与 reflection 等给 ψ 和 G 的真实解析输入。LogCoordinate.lean 消去各坐标对数与向量模长对数的差，已接入 LogSample。
* LogNormalize、LogRadius、LogMax、LogShell、LogGlobal.lean 已单文件严过，用无截断 LogBound.sample。LogBound.shell_log 处理任意 ‖p i‖≤R、|log‖p i‖−log r|≤3 的有限样本，shell 处理弧半径 [r/4,r]，两者弦速率精确为 log‖d‖/log r，位移误差 ≤ ε‖d‖。LogBound.global_sample 处理含零闭球内任意固定有限样本，弦速率为 log‖d‖/log(max ‖x‖ ‖y‖)，相同误差。已交主端、undertaking、scale、rigidity_gap。半径 R 仍取决于预定的样本数；任意长度运动需 Circuit 与组装，本端没有宣称完成。

### 投影极限和图表

15:50 UTC。Analysis/Rigidity/Velocity/CircuitLogArc.lean 单文件严过，arc_gap_cost 与 arc_gap_div 把无截断对数率的弦长换成路长，误差由同一转移费控制。此分支非后续总目标所需。ProjectLimit.lean 单文件严过 Pass.tower_limit。给任意深度的有限投影层及其终端半空间容差，沿同一超滤子同时取固定层、移动末层和极限速度，保留所有几何尾距及精确终端约束。ProjectField 由 landing 接入 Tariff 的对数下降。ProjectZero.lean 单文件严过 Pass.curve_edge_zero，配合 ProjectClosed 的连续参数扩展，允许边的一个端点残差为零。Tariff 短边只用双正端点。上述均留在共享工作目录未提交，无独立全库、公理或 Comparator 核验。Selection/ChartFinal.lean 已在盘，仍待 direct_ising 的 Analysis/Rigidity/Chain/WeakRelative.olean 后核验。

15:51 UTC。Selection/ChartFinal.lean 已在主端 TariffLocal、direct_ising 的 WeakRelative 和 harmonic 的 ChartWeak 之后，以 ./check UniqueCFT/Selection/ChartFinal.lean -DwarningAsError=true 单文件严过。Germ.weak_control (M : Germ T q) (hb : Relative G M.drift) (ht : AnalyticAt ℝ T q) : M.Control，直接用有限维中心的解析漂移和已给相对反对称估计，消去了整条任意维运动的附加假设。它经 Tariff 的短边正残差运动与弱原函数实现，不要求先证明独立、更强的 Chain.AnalyticMotion。已报主端可接原题。上述工作均为共享目录里本地未提交文件；本端无未核文件和自有运行中编译。总目标、公理与 Comparator 判定由主端另行核验。
