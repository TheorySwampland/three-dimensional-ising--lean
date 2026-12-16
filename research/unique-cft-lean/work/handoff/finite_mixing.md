# 格点混合与转移

2026-12-15 10:55 UTC。以下路径均相对 [UniqueCFT](../../output/UniqueCFT/)。这些模块已逐文件增量检查。项目主目标的剩余条件见[核验状态](../STATE.md)。

## 原格

* [Lattice/Mixing/Extreme](../../output/UniqueCFT/Lattice/Mixing/Extreme.lean) 把任意实背景下的有限表赔率归约至零场分别接线。输入自 `Analysis/Odds` 系列的有限表代数及 `Lattice/ExternalField/` 的极端场比较。配对原格任意符号观测量用 `Mixing.covariance_of_crossRatio`。
* [Crossing](../../output/UniqueCFT/Lattice/Mixing/Crossing.lean) 的 `replicaCross_le_correlation` 给两副本穿越概率上界。按 `Bond`、`Expansion`、`Flip`、`Odd`、`Difference`、`Even` 读取有限图的 Edwards–Sokal 展开和奇偶分解。任意一阶矩用 `Projection`、`Relative`、`Double`、`DoubleMirror`。镜像与无限体积桥另见 `Lattice/Mirror/`。
* [Physical](../../output/UniqueCFT/Lattice/Mixing/Physical.lean) 的 `Mixing.exists_physical_exterior`、`exists_physical_boxes` 允许随格距移动半径，第一盒反射奇时得一个额外幂。幂次来自同一枚真实伸缩协变子列极限及其分离核。这里仍需该子列前提。`Unrestricted` 给奇偶化简。
* [ShortShell](../../output/UniqueCFT/Lattice/Mixing/ShortShell.lean) 的 `PlaneShell.exists_background_shell_all` 用固定局部能量处理任意小的正缓冲。`Lattice/Mixing/Narrow` 的 `pinned_label_l1_of_cover` 在任意额外钉扎下给两局部标签的总变差估计，允许重叠分片。
* [Germ](../../output/UniqueCFT/Lattice/Mixing/Germ.lean) 以真实临界态上半空间与下半空间读数的均方差控制平面条件预测误差。`GermChain`、`GermBulk` 把多片预测损失传到平面曲线及远场。`GermLimit`、[GermVolume](../../output/UniqueCFT/Lattice/Mixing/GermVolume.lean) 将有限盒的有号后验配对差送至 `Transfer.atom`。具体总入口为 `Transfer.exists_volume_separator`，输出 `Transfer.ReportGap`。

## 观测

* [Lattice/Even/Sample/Separated](../../output/UniqueCFT/Lattice/Even/Sample/Separated.lean) 的 `Sampling.separated_sample_even` 对任意阶分离组及正整数倒数格距给全偶格点的上下取样。`Substitution` 用各坐标的均方逼近和子积的二次矩界作逐项替换。实际极限见 `Lattice/Even/Moment`。
* [Conformal/ObservationBoundBox](../../output/UniqueCFT/Conformal/ObservationBoundBox.lean) 的 `Spin.measurePreserving_boxPattern` 将 Gibbs 盒直接投影到题面的有限柱概率。`ObservationBoundBoxLimit` 用 `Observation/CellLawLimit` 的 Fatou 引理传递任意可测噪声下的一阶绝对矩界。`ObservationBoundBoxLog` 传递一对对数似然在第三个模型下的二次矩界。每个固定支撑只需共尾盒，后续接 `ObservationBoundSignalExhaustion`。实际路径合流见[观测说明](../OBSERVATION.md)。

## 模与熵

* [Analysis/Modular/Gaussian/Orbit](../../output/UniqueCFT/Analysis/Modular/Gaussian/Orbit.lean) 的 `motion_wave_shift` 对任意复参数给出强极限模群的相位作用。该目录的 `Basic`、`Morera`、`Wave` 分别给闭区间端点连续、分离线性映射下的矩形判据、连续函数空间范数下的整性。
* [Entropy/Purification/Information](../../output/UniqueCFT/Entropy/Purification/Information.lean) 的 `Chart.row_information hΩ P i` 给互补两行逐项可积与积分和。零边缘权重单列，正权重以 p²/t 反演。`Bound` 用两次 Cauchy 不等式给逐行尖锐上盖。`Orthogonal`、`Scale`、`Split` 组成变分上下确界的实空间正交分解，借助 harmonic 与 orbit 的矩阵放大、对偶和投影引理得到逐行恒等。central 通过 `WordRowIntegral` 对角化求和。

* [Entropy/FiniteChain/Chain](../../output/UniqueCFT/Entropy/FiniteChain/Chain.lean) 的 `finiteChain_of_relative` 用相对熵链导出有限矩阵侧链律。`Purification/Rescale` 与 `FiniteChain/Uniform` 给等权参考态的行变元代换，`RowSum` 和 `Assembly` 接总体变分，`Erase`、`Compression`、`Relative` 接平均映射。`Dimension`、`Fusion` 证明两图乘积的维数及平均与图册无关。实际相对熵链和真空入口另见 [Conformal/WordVacuum](../../output/UniqueCFT/Conformal/WordVacuum.lean)。

## 脉冲

以下路径相对 [Entropy/Pulse](../../output/UniqueCFT/Entropy/Pulse/)。这些定理约简了所需假设，局部几何和上界仍为显式前提。

* `Increment`、`Cap`、`Recovery`、`Tail`、`Mixed`、`Window`、`Charge` 从有限互信息给出混合增量等式，经模共轭和相对交换子截断推广至无界楔。`RailWindows.family` 见 [Construction](../../output/UniqueCFT/Entropy/Pulse/Construction.lean)。该构造只取一次有限远尾费用和逐个窗的辅助有限楔。公共下剖面变化给出的 `RailFamily.signed` 与所取下剖面无关，见 `Signed`。限制到合法子段族的换基见 `Rebase`。
* `Placement`、`Reading`、`Expense`、`Attachment` 把同一子段在两枚真端盘的读数写成实际两次切割的和，带臂单侧费用控制读数误差。`Match`、`Approximation`、`Insertion`、`Openings` 将同时局部变化接到 `Path.Openings`。 `Normalization` 用带肩轨道定义 `signed`，并证全平直词费用为零，`CostScale` 从共同下剖面的两份线性费用给 `LinearCap`。
* `Platform`、`Comparison` 按背景符号分两类真片，凸性只需有限测试的中点比较。`Hull` 从内穷尽恢复固定矩阵与外交换子的互信息，`Uniform` 以最大测试区有限费用控制整个开口的余项。[Affine](../../output/UniqueCFT/Entropy/Pulse/Affine.lean) 的 `chargeAt_affine` 使紧支背景的等价比较通过两种不同的截断扩展到仿射尾。这里仍需几何的并等式与真片消失估计。
* `Removal`、`Station`、`Mount`、`Align` 从两次实际切割费用有限推出子段由相对交换子恢复。先切右臂再切左臂，空臂用矩阵因子。`RailSchedule` 以 `RailTests` 的紧支测试和 `RailWindows` 统一处理真实有肩轨道。

## 检查

在 [output](../../output/) 下运行 `./check ../draft/MixingCheck.lean -DwarningAsError=true`。2026-12-15 10:01 UTC 该脚本审计 91 个已导入相关模块的 628 项定理声明，未发现超出 propext、Classical.choice、Quot.sound 的依赖，也未导入题面或参考答案。整体 Lake 构建和 Comparator 核验由主会话统一处理。

下一步接一般外架局部形变，仍需两向几何接回、局部真片费用消失与变分上盖。

## 2026-12-15 12:01 UTC 交接

本节更新上面的下一步。Owner 余量停工指令由 locality 转达。本代理没有未完检查或后台进程，未提交。下列模块在共享工作树的 `output/UniqueCFT/`，新增文件尚未由主会话合并。其中 Lean 模块都已各自经 `./check 路径.lean -DwarningAsError=true` 通过。最新单文件是 `Conformal/Pressure/ThinCover.lean`。约 11:13 UTC 的 `../draft/MixingCheck.lean` 已审计 194 个相关模块的 1644 条定理。之后新增的声明仅作逐文件严检，未再运行汇总审计。hankel 已将 `Entropy.Pressure.Packing` 的同名声明改作 `Direction.sum_all`，仍待主会话总合流复验。

### 新增模块

* `Entropy/Pulse/{AffineMatch,Deformation,Passage,Plate,Stages,Budget}`。由 `ChangePath.four` 接 `Stages.synchronized`，再由 `Synchronized.table` 组合真实路径表。后者仍需几何合图、单步延长费用、总上盖和保护项。
* `Entropy/Pulse/{Translate,Spread,Average,Density,MovingLimit,LocalUpper,Ramp,RampBound,RampIntegral,RampStack,RampChain}` 和 `Conformal/Pressure/{Local,Background,Flat,Patch,Many,Compact,Rail,Turn,Cover,Side,Aligned,Roof}`。将剖面分成 n 个相同增量、共同背景混合比较后做平移平均，给 `Pressure.ShiftWindow.density` 与局部密度上盖。有限支斜坡用 `Raise.induction_lip` 分解。 `SideRoof.align` 与 `aligned_alterations` 仍需每个孤立变形的 `PairedOpening` 和统一护顶。reflection 接多段合流，law 接 Deformation，hankel 已补 `Conformal.Pressure.Remote`。
* `Geometry/Sector/{Separation,Opposite}` 为 ding 的 hair.md 解决有限例外尖端的严格类空性和相反抛物线域。
* `Model/{IsolatedRadius,IsolatedNeighbor,ThinWindow}`、`Entropy/Pulse/Thin{Series,Window,Motion}`。单一初始半径的所有四倍半径同时有效，任意固定长度的 `seriesCost` 趋零。ward 的 `Model.Isolated` 已直接由平衡切向给重建网的 `h.thin_control hR hα ha`。
* `Conformal/Pressure/Thin{Frame,,Bracket,Dual,Choice,Opening,Union,Cover}`。按 fixed-point-subtraction/work/{vanish,balanced,signcut}.md，`SeparatedTilt.tendsto`、`.tendsto_reflected` 给真实 Kinematics 的两个楔方向条件费用趋零，允许外侧两组件。 `Notch.Choice.dual` 用已有 `Choice.recover` 加强平移连续性，不需要缩放对偶。 `ThinPlane.dual`、`.pair_dual` 保证所有充分大的推进倍率下精确开口对偶，`.cover` 由 `2*g ≤ f` 及 `Roof f` 得 `(G.net.cut g).commutant ≤ join (G.net.cut 0).commutant (thinOpening G.net ht f)`。取任意 `t→0+`，平面是 `q=t²v`，`thinOpening` 是该平面 0<v<f(x) 的开发展，`thinAbove` 是 v>f(x) 的开发展。 `ThinBracket.eq` 以真实压力 `opposite_profile_charge` 及前述极限证明矩形费用相等，仍有几何前件。

### 下一声明与未闭合项

先写 `Geometry/Pulse/AnchorShadow.lean`。目标给 `σ : Slice`、开集 `O : Set ℂ`，若 `plane '' frontier O ⊆ σ.graph`，则 `∀ p ∈ develop O, ∀ q ∈ σ.graph, ¬ spacelike p q → q ∈ develop O`。用 `shadow q` 为闭球且连通，若其避开 frontier O 则全在 O 或全在闭包外，后者与 `spacelike_develop` 矛盾。若碰到边框，则 `σ.separate` 迫使 q 就是边框点，与 p 的条件矛盾。同证任意 tilt 后的开发展，先取逆像，调用 `tilt_spacelike`。此条件对交集保持，供 `Records.compactTests_of_slice` 和 `Propagates` 用。

locality 原先拟写而尚未落盘的 `Geometry/Pulse/Anchor.lean` 目标为固定 O=rectangle u v D，f,g 为 Roof，f 支撑在 [u+δ,v−δ]，g 支撑在两侧 (−∞,u−δ]∪[v+δ,∞)，高度均 ≤δ/2，0<δ，2δ<D，u+2δ<v。对 0<t<1 取 W=opening (t • (fun x => max (f x) (g x)))，需共用的 `σ : Slice` 含 `plane '' frontier O`、`tilt ht 0 '' (plane '' closure W)`、`plane '' {z|z.im=0}`。复用 `Geometry.Pulse.{SliceTilt,SliceUnion,NotchSlice}`。另证两份带上沿的开口分别在 `develop O` 和 `develop (closure O)ᶜ`。

再做 `RemovedPair`。令 Q 的区域为 develop O，B 为 `region 0 ∩ develop (closure O)ᶜ`，Core 为 `tilt ht 0 '' develop (Notch.upper (t • max f g) 0)`，left/right 取 Core 与 Q/B 的交。用上述因果性质和 `Propagates`，在 O 的三条边用 `HorizontalRemoval` 和 `.vertical` 局部补缝得 `join left right = N.alg Core`，再由 `ThinPlane.pair_dual` 给 `RemovedPair.core`。在另一屋面的倾斜切口用 `Notch.Removable` 补缝给 `join right X = B`。 `Records.compactTests_of_slice` 给 right 的矩阵逼近。 `thinAbove_le` 给左右剩余区到目标切口的包含。增片还需反射后 `Enlargement.cover` 的共同图与矩形拼接。后续由 `ThinBracket.bracket`、`AffineTest`、`PairedOpening` 接到 `aligned_alterations`。尚未获得无条件路径费用表、全极限或唯一 CFT。

## 2026-12-15 13:28 UTC 接续进度

以下各项为本轮共享工作树内的新增或更新模块，路径相对 [UniqueCFT](../../output/UniqueCFT/)。逐文件严格增量检查使用 output 中的 `./check UniqueCFT/...lean -DwarningAsError=true`。本轮未做联合审计、全库编译、Comparator 或提交。此前单独审计不涵盖新增模块。

### 固定矩形

* `Geometry/Pulse/{AnchorShadow,AnchorPartition}`、`Entropy/Pulse/Short/Screen`、`Entropy/Pulse/Variation/Filling`。由共同类空图穿过精确边框，给局部开发展上的稳定性、左右切片分割和倾斜逆传。末项给费用有限下的变形闭合。
* `Conformal/Pressure/{ThinRim,ThinRejoin,ThinRemove,ThinRectangle,ThinAffine}`、`Conformal/Pressure/Opening/{Transfer,Limit}`。已消去旧交接中矩形本身的 RemovedPair 和增片费用前提。`ThinPlane.affine_price` 在带仿射远尾的任意有符号 Lipschitz 背景下给固定框费用等于平面费用，所需实际 ThinPlane 模型接线见 harmonic 负责的 Model/ThinPlane、Model/ThinAffine。共形性与全局唯一性仍由其余组继续。
* `Geometry/Pulse/Short/{AffineBox,PairScore}`、`Conformal/Pressure/Opening/{Select,Cost,Regular}`。`ThinPlane.regular` 可在两次放置中共用一对正则内、外框，内域等式、环域 ClosedOver 和仿射远尾费用有限由同一对矩形实现。

### 环端值

* `Lattice/Isolated/{Full,FullTransfer}`、`Lattice/Loop/{ContactRing,ContactPrice,ContactRadius}`、`Model/Loop/Contact{Ring,Term,Bound,,Uniform,Regular,Actual}`。对所有采样帧统一控制整个外域互信息，恢复双圆盘项。`FixedArmLimit.contact_difference_of_regular` 已接 scale 的 track_bridges、ward 的格上桥估计与两枚固定好半径，包含实际标签分布下的控制收敛和可数例外。余九个曲切口各自的 CutTransfer。
* `Lattice/Curve/{Bridge,Merge,Collect,RegionInner,RegionGroup}`、`Model/Loop/Group`。从两份接触量和四组正距互信息恢复合并接触量，支持空族及依序有限合并。内部化记录与原分区，处理补集和远端组合的边界。RegionInner 后由 twopoint 同步了 Gate.Opens.deep 的先读区域约定并严检。
* `Entropy/TypeI/Localized`、`Lattice/Curve/Outer`、`Model/Loop/{Outer,OuterPort}`。以收缩运动的对角矩阵系数和反运动对角系数保持另一个不相交窗口，证明有限个正距可内缩窗口之并的外正则与精确对偶。`GNS.gate_exact`、`FixedArmLimit.group_regular` 只需各局部四角 RegularUnions，前缀精确性已自动处理。第一轮 outerBase 和完整两臂由 `h.outer_regular`、`h.outer_transfer` 直接恢复。
* `Lattice/Curve/OuterReading`、`Model/Loop/Opening{Reverse,Cost,Shape,Split}`。给无界一侧时的对偶交换、OffSeam 两域读数与代数等价、无界洞的下盖和链式恢复。合流文件 Model/Loop/Opening.lean 已接 ward 的 DeepTransfer 并严格通过。移除 Gate.OpeningDual.first 后重新严检通过。

### 2026-12-15 13:35 UTC 补充

* Model/Loop/GroupRestore.lean 的 h.restore_group 保留显式 hrestore 假设作为备用。主线 Model/Loop/Extract.lean 的 h.extract_near 把先读标记的提升损失和剩余部分合并在一个下盖中，使整个论证无需护片并的额外对偶性。已由 gaussian 移除 Gate.GroupDual.restore。两文件在移除该字段后都通过逐文件增量检查。
* 下一项为协助 inversion 对 Gate 混合对偶性作同步选参。direct_ising 已接 OuterAlgebra 下的不相交记录，scale 负责顶层可数例外几何，profiles 负责第一轮内凹区域与反转的二轮几何，gaussian 负责本组的最终合流。本轮尚未触及总入口、全库编译、全公理核验或 Comparator。

### 2026-12-15 13:55 UTC 补充

* Lattice/Curve/{FlexMap,Flex,Protect} 已严过。LineCut.Bend 允许保持两翼和 Lipschitz 常数独立调节横向两路阈值。LineCut.exists_protection_frame 允许任意逆映射 Lipschitz 的平面同胚，通过固定可数的圆盘有限并族，在变动坐标中得到双翼护片。另有 exists_protection 与 exists_protection_center 特例。
* Model/Loop/{MarkedCenter,StateJumpCenter,AdmittedCenter} 已严过。给任意固定缩放中心，配合曲线可填缝少量偏差，恢复按同一参数对全部混合记录与护片选取的可数例外集。已交 profiles 做内凹反转几何，已纳入 scale 的 ContactLimit。
* Lattice/Loop/ContactShift、Model/Loop/{UnitContact,ContactDilation,ContactUnitLimit,ContactDifference} 已严过。接入 scale 给出的真实单位圆九组传递 GNS.unit_contact_cuts，最终 FixedArmLimit.contact_difference_limit h k hl hα d 消去此前所有接触项的传递假设。对原列 t,u 具同一 FixedArmLimit 场，AngularProbe 有 localRadii，α 正，d 是给定模型的 LoopData 时，测得的两列 contact 之差趋于 0。已交 rigidity_gap。
* Model/Loop/Splice/{Channel,Opening} 已严过。双垂直站的中心洞严格收缩，四个开域处理同时避开可数异常。Splice.Wall.gate_opening_raw h hc hp he 用局部直管外正则完成端口前缀及四角精确性，不需 AtRadius；w.gate_opening H h ha hc hp he 保留原协作参数接口。已交 twopoint。下一步 Lattice/Loop/Splice/Room.lean 的远翼闭集严格扩张。
* 本轮仍无提交、无全库编译、无联合公理或 Comparator 核验，各上游核验范围以主端为准。

### 2026-12-15 14:27 UTC 补充

* Lattice/Loop/Splice/Room 已严格检查，Guard.remote_room 由远翼的横截线符号和半径界保证翻倍参数后的严格余量。Model/Loop/Splice/Inward/Group 已严过 p.tight_gate_of_opening H h hc ho，真实 hc 由 scale 的 h.core_corners，ho 由 undertaking 的 p.tight_opening_dual，末端交 gaussian。此前 Lacia 与 undertaking 同时尝试 Inward/Channel，我的未完成草稿已移至 draft/FiniteMixingInward{Channel,Pull}.lean，勿纳入正式核验。undertaking 已恢复其自己的 Inward/Channel 并完成相应开口。
* Analysis/Rigidity/Arc/{IdealLength,Length,Compact} 均严过。用 Module.length 计算一维局部整环中任意非零理想模标量后的长度；任意分式域子代数 B 的 B/(a) 由共分母理想覆盖所有有限向量，得到有限维与商维数上界。inversion 已接正规化和 DVR。Arc.linear_compact 和 Arc.compact 由有限自洽条件延拓线性映射，允许方程带不同的任意输出空间。conformal_gap 已接正式多元幂级数。draft/FiniteMixingArc.lean 是早期查 API 文件，未纳入正式库。
* Analysis/Rigidity/Approx/{Complete,Preparation,Shear,First,Regular,PowerDivision,ConvPoly,ConvPrepare} 均严过。形式 Weierstrass 制备、正规除法、三角剪切可逆性与最低权项选择合成 prepare_nonzero。除幂唯一性及常数保持交 plane_entropy，收敛制备与多项式余项交 gaussian。保留坐标系的三角归纳无需返回旧坐标微分。Conv.div 由 direct_ising 承担，Conv.fromPoly 和正规变量兼容性由 coulomb 承担。
* 最新分工转向 Model/Report/Null/SymmetricReading.lean 的真实对称层读出，与 central 及 profiles 对接。所有正式项为本机未提交源码，本端未作整体审计。

### 2026-12-15 14:42 UTC 补充

* Lattice/Report/Spatial/LayerNorm.lean 已严过。r.pull_fixed 取每个局部片的读值零锚与标准化不变性，再经范数极限得到全体翻号与空间重标下的不变性。交 profiles。
* Model/Report/Null/{ReadMotion,SymmetricReading,CubeReading} 均已严过。readField_tendsto 在锚字母随重标移动时保留原极限，read_relabel 由实表记录的同变性直接给物理读出。symmetric_reading_level 对任意实能级 d、任意快速局域且翻号偶立方不变的 F 都成立，无需有限支约束。mark_reading_energy 给任意 d 的有限环延拓版。均交 central。
* Analysis/Rigidity/Gradient/{Length,DVR,Chart} 均已严过。不限制剩余域，利用有限生成子模的长度统一上界、严格扩张时长度加一，得一般一维整环的正规化 Dedekind。exists_dvr_map 将任意 Noether 整环的任意非零非单位保真嵌入 DVR，存在复系数结构时所得剩余域有特征零。bad_chart 经分式图给所有有限个比值分子被同一非单位整除，交 gaussian。下一步 LowerFixed 与 ArcInclusion 已落盘正在检验。所有项目均未提交，未代主端跑总库、Comparator 或联合公理。

### 2026-12-15 15:02 UTC 补充

* Model/Report/Null/{LowerFixed,ArcInclusion} 均严过。低于能量三时，缩放乘子与一之差是单位，以有限环滤过逐层推出投影后不动向量为零。F.arc_inclusion 把真实三层投影与嵌入给 geometry_gap 的合流。
* Lattice/Report/Spatial/{CubeInduction,TableAverage} 及 Model/Report/Null/PairAverage{,Projection,Residue,Compatible} 严过。用自旋平均再立方平均取严格不变截面，实部等于原径向截面，跨层投影、微分和两点核相容。F.pairAverage_sub 由 ding 接，已严过。PairAverageMotion 与 PairAverageLimit 已落盘，排队待验。关键主线仍保留原 F.pairSection，在单处插入改用平均版做比较。
* Model/Report/Profile/InnerPrimary 严过。能量三的纯量分量与原多点核恰好匹配，接 law、sweep 与 ding。Lattice/Report/Arc/Contact/Compose 严过。任意负幂衰减即使在左右恢复外层转移幂后仍趋零，接 geometry_gap。实际内项 Lattice/Report/Arc/InteriorFixed 与 Model/Report/Profile/InnerSymmetry 正在严检。注意原未平均的截面只在模 invisible 时对称；必须先证明平均版严格等式，再通过双方之差的上述快速衰减抵消误差。V 需全体立方对称，只有 ScalarDensity 不足。

### 2026-12-15 15:05 UTC 补充

* Lattice/Report/Arc/InteriorFixed 与 Model/Report/Profile/InnerSymmetry 已各自严过。旋转后的有限窗交叉项经逐点置换和对称径向 taper 完全相等，真平均截面的内项由 mark_reading_energy 给出投影等式。已交 geometry_gap 的 Model/Report/Spatial/ArcInnerFrame 及 ding。未平均截面的测度误差走 Contact.interior_zero，实际证据范围仍以主端整个链条审计为准。

### 2026-12-15 15:07 UTC 补充

* Model/Report/Null/PairAverageMotion 与 PairAverageLimit 已严过。全部分配给本端的正式 Lean 文件已逐文件增量严过，未提交，无本人遗留检查进程。严格不变代表可直接作标量对偶截面并定义两点极限；当前主线在单槽误差消除处通过 F.pairAverage_sub 比较，原多点核仍为未平均截面。未作全库检查、联合公理或 Comparator。下一步看 Velocity/Chain 的实际缺口。

### 2026-12-15 15:45 UTC 补充

* 本段路径均相对 output/UniqueCFT/Analysis/Rigidity/Velocity。RateRay（direct_ising 起草交本端修正）、BlendIncrement、BlendSharp、CenteredField 严过。单中心速率在全部同心球同取，径向场有 Increment ((C+1−ε)/2) (1−ε) 的精确双侧界。不同中心之间的兼容性不由此推出。
* BallCertificate、IncrementVariance、IncrementObstruction 严过。有限样本上任意一次放宽旧速度余量，新点半空间与全部旧球交的不可行性给出凸权、法向、二阶矩方差增益完全保留的证书。交 direct_ising。
* EdgeSeparator、EdgeEnergy、EdgeForce、EdgeLength、EdgeKKT、EdgeTest、EdgeBudget、PathBudget 严过。任意有限不重复样本闭凸靶，含一个有界靶即可达到最优 Lipschitz 斜率。Edge.increment_extremal 给活跃边正权、零对角、各点的入法向平衡。Edge.mean_speed 只需任意边权下均方速度与工作量上界。Path.mean_speed 则仅需任意相邻权下工作量下界和点态 body。系备用判据，未据此宣布 AnalyticMotion 成立。
* GroveSample、GroveHelly、GroveBase 严过。Grove.certificate 用 harmonic 的 GroveSeparate 给任意半空间族失配的 d+1 子测试的非负乘子证书。Grove.test.smul 与 Grove.closed、Grove.convex 对广义 H 终端成立。已交 euclidean、classification，GroveTransition 直接使用。ProjectRadius 严过，给 landing 的塔截断导数及公共半径条件。全部正式 Lean 改动保留未提交。未运行总库、公理审计、Comparator。

### 2026-12-15 15:52 UTC 补充

* Analysis/Rigidity/Chain/TariffWorkSum.lean 已严过，Decrease.work_deriv 合并整条折线的导数并消去共享端。交 orbit 用于 TariffImprove。相似名称 TariffWork.lean 归另一端，最终接口不同。备用长边数值估计仅保留在 draft/FiniteMixingTariff.lean，未严检且无需入库，正式线由 TariffShort 覆盖。
* 本端没有未完成的正式文件或运行中的进程。此前旧 ContactDifference.lean 是辅助末端，未见正式入口导入，晚于其初次检查的 ContactLimit 有重编。主线增量日志见 work/check/unique-incremental.log，Model.UniqueLimit 与 Comparator.Unique 的 Lean 检查已记录 OK。正式 Comparator、全库复核、公理结果由主端单独上报。
