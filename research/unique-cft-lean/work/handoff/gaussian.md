# 高斯观测与模对数

2026-12-15 10:18 UTC。下列路径相对 [UniqueCFT](../../output/UniqueCFT/)。正式文件已逐项严格增量检查。完整观测路线见 [OBSERVATION](../OBSERVATION.md)，主目标见 [STATE](../STATE.md)。

## 有限观测

* `Observation/Gaussian*` 处理有限维标准高斯平移、正交分解、分部积分和 Bessel 界。`Observation/Mixture*` 给出有限信号似然、任意权双副本、后验梯度、条件矩张量展开和模型与输入不同的真实条件法。
* [MixtureInverse](../../output/UniqueCFT/Observation/MixtureInverse.lean) 的 `Mixture.rpowBound_of_amplified` 对任意有限概率先验、任意实阶 a ≥ 1，从放大信号 tS 的二阶矩上界 K 同时得原似然的 ±a 阶矩上界 K，其中 t² = 1 + π²a(a+2)/8。先对两份独立后验使用 Jensen，再以高斯旋转不等式吸收逆矩。[MixtureConditionalInverse](../../output/UniqueCFT/Observation/MixtureConditionalInverse.lean) 允许任意外部记录的概率律。`Observation/SignalRatioAverage` 给正交方向后验均值差的平方和界，已接入 `Lattice/Observation/HitAverage`。
* `Observation/Signal{Block,Color,Subgaussian,Predictor,Dyadic,Global,Volume}` 和 `Lattice/Observation/Signal*` 由同色格盒条件平均的次高斯界、尺度和格点剂量估计得到有界域内任意固定放大率的统一二阶矩。由自由盒耗尽到 `Spin.mass` 后，[ObservationBoundSignalAligned](../../output/UniqueCFT/Conformal/ObservationBoundSignalAligned.lean) 处理全图与掩膜，[ObservationBoundSignalTensor](../../output/UniqueCFT/Conformal/ObservationBoundSignalTensor.lean) 的 `hg.local_log_zero_of_tensor` 将每阶空间矩张量趋同转为真实掩膜样本上的局部对数差趋零。
* [Probe/LocalWindow](../../output/UniqueCFT/Conformal/Probe/LocalWindow.lean) 从 `KernelEstimates`、`Spatial`、小窗条件和真实输入矩得到单片对数差。磁权可随网格变化。[Deformation/WindowScale](../../output/UniqueCFT/Conformal/Deformation/WindowScale.lean) 选取固定细化整数 k。[ObservationBoundSignalExhaustion](../../output/UniqueCFT/Conformal/ObservationBoundSignalExhaustion.lean) 允许每个网格按任意最终条件选自由盒。[Deformation/WindowStep](../../output/UniqueCFT/Conformal/Deformation/WindowStep.lean) 给 `LocalExperiment.log_change_of_window_step`，实际接入 `PathExperiment` 与 `PathChange`。

## 模理论

* `Analysis/Modular/Periodic/Rigidity` 对周期一、增长指数低于 2π 的整函数用 q 坐标和 Liouville 定理证明常值。`Periodic/Strip` 用矩形 Morera 拼接两条边值交替相等的有界全纯带。`Periodic/Puncture` 允许下边界缺一个点，用 Schwarz 反射和消去有界孤立奇点证明实边值时常值。
* `Analysis/Modular/Generation/Core` 的 `membership_of_graph_tendsto` 在交换代数真空轨道的两侧传极限，允许图逼近算子的范数无界。`Generation/Matrix` 使用真空三乘积共同平移恒等式。[Conformal/Modular/Generation](../../output/UniqueCFT/Conformal/Modular/Generation.lean) 由单侧 `SmoothCore` 给模自同构与 J 实现交换代数，已在 `Tomita` 消掉光滑核前提。
* [Analysis/Modular/Logarithm](../../output/UniqueCFT/Analysis/Modular/Logarithm/) 的 `Basic`、`Score` 给预解式差及其图变分公式。`Spectral` 使用 OSReconstruction 的有界自伴算子标量谱测度，强逼近排除两个端点原子。`Scalar`、`Fubini` 用 4/(1+t)² 控制可相消的部分，从平均差的可积性推联合绝对可积。`Derivative` 的 `hasDerivAt_motion S x hi` 只需正半轴上的预解式差可积，模流对角元在零点的导数为 i·entropy/(2π)。
* [Conformal/FiniteChain/PanelLog](../../output/UniqueCFT/Conformal/FiniteChain/PanelLog.lean) 的 `Panel.relative_add` 由共同支撑角上的三条运输等式和三项变分积分的可积性得到相对熵链式法则。运输算子的具体实现已在 [FiniteChain/Result](../../output/UniqueCFT/Conformal/FiniteChain/Result.lean) 汇合，对任意单位向量成立。

## 扩张严格性

2026-12-15 10:48 UTC。[Conformal/Strict/Result](../../output/UniqueCFT/Conformal/Strict/Result.lean) 的 `Algebra.spatialRepresents hΩ` 给任意单位向量的 `Gain.Represents`。`spatial_transport` 与 `spatial_expand` 在可分空间给出窄管相对闭性沿有限外区费用传播及扩张对偶。这里没有矩阵边缘态忠实或两个支撑空间嵌套的额外前提。

* `Analysis/Modular/Logarithm/{Resolver,Polar}` 将加权图最优解的第二分量识别到模共轭。只需两份预解向量在参数趋于一时沿一列相等。预解递推恢复所有幂矩，连续函数演算与低频截断给出极分解。异空间的图交织与伴随交织见 `Analysis/Modular/Generation/Pair`。
* `Conformal/Strict/{Lift,Score}` 逐个支撑角将最优图对提升到同一环境空间。大代数上预解式的增益是两个提升图对之差的加权平方范数。因而相对熵相等强制两角的模共轭向量相等。`Panel` 将此结论施于纯态与均匀矩阵参考态。`Stable` 给代数和交换代数的共同真空轨道稠密。sweep 的 `Diagonal` 识别均匀参考态对角块的共轭。`Transport` 的代表元是两次真空模共轭，与测试矩阵因子无关。

## 半侧平移与压力

2026-12-15 11:51 UTC。新增模块沿用本单元的三组接口。

* [Logarithm](../../output/UniqueCFT/Analysis/Modular/Logarithm/) 的 `Strip`、`Window`、`Exponential` 由 Tomita 图得到闭带边界、指数矩和复时间轨道的谱积分。由 `Converse`、`Secant`、`Tangent` 可从有界的一列 Laplace 斜率推对数可积，再取所有斜率的极限，轨道增量在端点为小于平方根阶。
* [Upper/Result](../../output/UniqueCFT/Conformal/Pressure/Upper/Result.lean) 的 `HST.sum_rule_of_outer` 设 N 为 M 沿正半侧平移 s 的像，仅要求 M′、N 上有限相对熵、单位向量及有限能量，推出 M、N′ 上也有限，并证明两侧相对熵差之和等于 2πs 倍能量。实参数的相对模轨道来自 `Orbit.Result`。解析延拓沿 z = −log(cos t) + it 使物理参数恰为 i s tan t。
* [Upper/Drop](../../output/UniqueCFT/Conformal/Pressure/Upper/Drop.lean) 的 `drop_le_minimum` 从 M 上有限熵即得斜率上界，原向量无需有限能量。`minimum_le_drop` 使用上述两份较小代数的有限性和有限能量。极限逼近见 `Approximation.Outer`，分裂上界见 `Split.Result`。

## 未来锥

* [Limit/Nested](../../output/UniqueCFT/Analysis/Modular/Limit/Nested.lean) 的 `nested_cyclic_dual` 由稠密集上的模导数界排除极限压缩的特征值一，`nested_derivative` 将强导数极限传给极限代数。[Logarithm/Domain](../../output/UniqueCFT/Analysis/Modular/Logarithm/Domain.lean) 与 [Monotone](../../output/UniqueCFT/Analysis/Modular/Logarithm/Monotone.lean) 将任意标准实子空间的强生成元域接到标量模对数的可积性、单调性和上下夹逼下的连续性。
* [ConeProbe](../../output/UniqueCFT/Conformal/Diamond/ConeProbe.lean) 给固定正热时间的稠密性及共同域，`heater_dense` 用自伴与反复二分排除零核。原场网的 `ConePhysical` 与加性完成网的 [CompletedProbe](../../output/UniqueCFT/Conformal/Diamond/CompletedProbe.lean) 分开。实际平面使用后者，入参 `CompletedHeights hμ hR hL ρ` 对每个有界局域算子和每个固定热时间要求一次 `AxisHeights`。取 0 < ρ、2ρ ≤ L。[ConeReading](../../output/UniqueCFT/Conformal/Diamond/ConeReading.lean) 已给固定左右端点的单调性和从下连续性。
* [CompletedLocal](../../output/UniqueCFT/Conformal/Diamond/CompletedLocal.lean) 的 `CompletedHeights.local_derivative` 将热向量上的菱形差恒等式扩张到小菱形实空间内任一物理时间光滑向量。两次极限均使用未来锥导数的闭图。两个有限菱形生成元之差本身无需闭性。

## 外扩角缝

[Outside](../../output/UniqueCFT/Geometry/Sector/Outside.lean)、[OutsideLimit](../../output/UniqueCFT/Geometry/Sector/OutsideLimit.lean) 和 [Conformal/Sector/Outward](../../output/UniqueCFT/Conformal/Sector/Outward.lean) 给出避开二次剖面精确对偶的路线。给定正带 c ≤ F ≤ d，取左右两份外扩相隔的角位置 z，故 F(z)=d。切换坐标 r=−1/(y−z)，常数背景成为 d r²，轮廓成为 r² F(z−1/r)。同时加任意 ε>0，四角可用普通圆盘的等式。新坐标的高度倒数等于原坐标在 z 处的 price，因而对原开域内点严格大于 d。令 ε 从上趋零，带纵向截断的开域恰从内穷尽变换后的开域。由强模极限得 `Modular.Sector.reverse_four`，回到同一标架后取导数，得到 `Modular.Sector.outward_add`。输入 `PositiveCorners` 是正最小值圆盘的四角等式，另需带两端的 `Admits`。有限多缝消去与平移连续性分别由 `Geometry.Sector.Level.Fill` 和标量模积分分支接入。二次剖面精确对偶本身仍未证明。

[Transfer/Tail](../../output/UniqueCFT/Geometry/Sector/Transfer/Tail.lean) 另给两盘拼接中不改变尾部的四份轮廓的截断同一性，及中间轮廓的共同上下界。

[DiskFill](../../output/UniqueCFT/Conformal/Sector/DiskFill.lean) 将 `DiskLaw` 直接接到 `fill_reading`。于是四角测度拼缝已无需假设抛物线区域与其几何补集精确对偶。[Cap/Constant](../../output/UniqueCFT/Conformal/Cap/Constant.lean) 的 `Cap.admits_constant` 同时处理平移和反射后的端点向量。先由 `Fit`、`FitDerivative` 给任意平移后的一只大截锥与普通楔强模域，再以 `Cap.Extension` 的同一曲率轨道给任意正曲率截锥的一阶矩。最后由 `Cap.Represents` 在新端点重取局域范围。热时间始终不变。

## 核验

在 `output/` 运行 `./check ../draft/GaussianAudit.lean -DwarningAsError=true`。上述分支的 72 条关键声明仅依赖 propext、Classical.choice、Quot.sound。运行 `./layer` 核对依赖方向。整库构建、提交与 Comparator 核验由主会话执行。

## 外部库核对

2026-12-15 10:24 UTC。已读两个 Comparator 的 `REPOSITORY.yaml`。本地 `output/.lake/survey/` 的 GitHub 根树均截断，OpenAI 的条目只到 `Analysis/MatrixSigning`。按同一提交 SHA 补取子树及源文件，缓存于 `output/.lake/survey/gaussian/`，脚本 `digest.py`、`subindex.py`、`pull.py`、`target.py` 按 Git blob SHA 核对原文。未加入正式依赖。

* [OpenAI/math d8a83e9](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/Analysis) 的 `ModularTheory` 88 个文件处理连续核与有限迹角，`ModularRecovery` 27 个文件的主定理要求态中心化子为标量。`KadisonKastler/ConstructedStateCocycle` 使用同一代数上的两个循环分离向量态与可分性。`OperatorAlgebra/BicommutantStrongStar` 的有限强星逼近已由本工程 `Amplification.exists_close` 覆盖。`KadisonKastler/HorizontalStripGluing` 原文件在本地 `./check` 严格通过，`Periodic/StripLine` 已允许任意开集。
* [PaperLib 6fbdced](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/OperatorAlgebraClassification) 的 `TomitaModularTheory` 用 TauCeti 的有界 Borel 演算和区间 [0,2]，主结论已由本工程 `Tomita` 覆盖。`FiberModularDisint` 处理可数骨架上的纤维分解。QIQT-H 的相对模流限于 Weyl 相干态或有限矩阵，QICLean 匹配项为矩阵版本，LocalAlgebrasLean 将 Haag 对偶作为网的性质。已核对的源码未找到可直接提供 Faulkner 变分、零面方向可加、扩张对偶或磁网几何识别的定理。

## 暂停交接

2026-12-15 12:02 UTC。按协调会话要求暂停。Lacia 本支已无运行中的增量检查。最后一次 `./check ../draft/GaussianAudit.lean -DwarningAsError=true` 对 72 条主声明仅发现 Lean 三项标准公理，同时 `./layer` 在当时的 4735 个文件上通过。尚未全量构建、合并、提交或做最终 Comparator 复验。

本页列出的本轮文件均留在工作树，重点是 `Analysis/Modular/Limit/{Nested,Separation,Truncate}`、`Analysis/Modular/Logarithm/{Domain,Monotone}`、`Conformal/Diamond/{Cone*,CompletedProbe,CompletedLocal}`、`Geometry/Sector/{Outside,OutsideLimit,Transfer/Tail}`、`Conformal/Sector/{Outside,Outward,DiskFill}`、`Conformal/Cap/{Fit,FitDerivative,Heated,Constant}` 和 `draft/GaussianAudit.lean`。补证见 [fillet-hair](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261215-unique-cft/work/fillet-hair.md)，该页链接已核对，尚未改共享 ATTEMPT。

下一声明是 `Entropy.Sector.PhysicalEnds hμ hR hL ρ`，由端点组装代理使用 `Cap.admits_constant`、`shift_axis` 和 `past_axis`，还要合并旋转截锥及两端同一非负函数的角均值。已有 `PhysicalEnds.of_tube` 将该声明、完成网传播、`DiskLaw` 与所有正参数的射线管等式接至 `CompletedHeights`。`DiskLaw` 的归一盘开口和原格到共同脉冲行仍需中央代理核对。本支未宣称唯一 CFT 主声明已完成；不必重启旧二阶矩等式来填角缝。

## 共形角缝与曲切口

2026-12-15 13:43 UTC。Lacia 本轮的下列文件逐个经 `output/./check UniqueCFT/…lean -DwarningAsError=true` 增量严检，留在工作树。合并、全量构建、最终公理检查与 Comparator 均由主端统一处理。本轮没有修改题面、上游输入、裁剪缓存或另开代理。上一轮的 72 条声明公理检查不覆盖本轮。

* `Geometry/Sector/{WingDevelop,WingDisk}`、`Entropy/Sector/Wing`、`Conformal/Modular/Sector/WingArm` 和 `Model/Wing` 给实际盘、左右翼、发展集、曲缝传播和完成网矩阵近似，已交 central 和 orbit 对接 DiskLaw。
* `Entropy/Curve/{Reading,Pair,Inset,Lower,Dual,Conserve,Frame,Separated}`、`Lattice/Curve/{Pair,Average,Null,Seam,Split,Arm}` 和 `Model/Loop/{Pair,Lower,Dual,Contract,Seam,Fill,Split,Arm,Frame,Separated}` 处理真实格点旋转平移平均、正距夹逼、精确对偶、相切探针下盖以及共同满测半径的直臂取等。入口 `FixedArmLimit.frame_pieces`、`FixedArmLimit.pair_limit`。inversion 改动 `FixedArmLimit` 后已代为复检 `Model/Loop/Arm` 增加 masked 字段。
* `Entropy/Curve/{Increment,Probe,ProbeMean,MixedPair,MixedLower,Chain}`、`Lattice/Curve/{Probe,Monotone,Enclosure}`、`Model/Loop/{Diagonal,MixedOutside,MixedExterior,RecordLower,ClassicalLower,BridgeFee,BridgeOutside}` 给混合网、亮出与放回记录的逐样本单调、含一侧或两侧经典记录的外域取交和任意无界侧的有限比较费。实际数据处理来自有限体积纯态、共同钉扎及真实磁列。与 twopoint、sweep、law、locality、ward、ssa 的实现依赖相接。
* `Lattice/Curve/{Region,Openness,Reverse,Window,Addition,Turn}`、`Model/Loop/{Reverse,Increment,Cost,Detach,Far,PinCongr,Admit,GateSide,GateDetach,GateGuard,GateCut,RestoreCut,GateExtract,Restore,Regular}` 逐条恢复整个 Gate 以及有界、余有界两种切面。主入口 `FixedArmLimit.regular_transfer h hα hw hb hu hv he ht`，其中 `hw : Windows B U V`，`hb hu hv` 为各自的 frontier 曲线覆盖，`he : ExactUnions M B U V`，`ht : RegularBridge (AtRadius ν t (GNS.unitContact hμ hR)) (Gate.Admitted M D) B U V`。这里 M 是完成网的 planeNet，D 是 GNS.diagonal。全程使用原格列和真实场，与 finite_mixing、profiles 等汇合。有界区域若需要全列收敛，可用 `h.subsequence hφ`、`h.extract hα` 后子列原理。
* `Model/Loop/{GateOpening,StateCenter}` 将一族线切口的真空数据拆成与保护片无关的四角条件及测量状态。下一步接 inversion 的 `GNS.countable_state` 与 direct_ising 的 `h.state_dual`，为几何端给出参数存在和 `Gate.Admitted`。具体物理端还须逐一核对后翼、真圆护弧、九组环弧、尖端切分的可增长性与各自四角。此处未宣称原 Ising 到唯一 CFT 主命题已经闭合。

## 两侧切口

2026-12-15 14:09 UTC。Lacia 在前一节基础上完成下列严格增量检查。工作树中均未合并，最终公理与 Comparator 检查仍由主端负责。

* `Model/Loop/{AdmittedJump,RegularDense}` 由状态增长、切口开窗、共同满测半径给出 `h.regular_of_line`、`h.regular_dense` 和 `h.transfer_of_good`。实际几何各自选用移动轴、固定轴或可数跳跃。另处理了 `Regular` 中 ExactUnions.swap 和 `BridgeFee` 中 LowerCost.bound 的重名，连同 `BridgeOutside` 已复检。
* `Model/Loop/Splice/{WallCorners,Wall,Estimate}` 用加大后的两翼同时做普通四角精确性、所有混合中间态和同半径真实接触。在共同满测列上，外站给出 `h.compact_splice hα hη` 与 `h.splice_estimate hα he`。这两项已经消去额外的 SpliceTransfer，原翼由有限格的单调性得到价格上界。
* `Entropy/Splice/Inward/Family`、`Model/Loop/Splice/Inward/{Shift,Selection}` 将长翼截止 L 增至 L(1+x/r)，避免右连续性坏集，再同时避开槽域、测量态和真实端盘半径的例外。入口 `Track.selected_transfer`。与 undertaking 协商后把 `Lattice/Loop/Splice/Inward/Slot` 的 slot 改名为 slotArea，已复检该文件及 `Model/Loop/Splice/Inward/{Channel,Opening,Shift}`。euclidean 另改 Cavity 的 tight_width 解决其与真正紧翼的重名。
* 14:11 UTC 已严检 `Model/Loop/Splice/Inward/Transfer`。用 direct_ising 的 `p.tight_grow`、scale 的 `h.core_corners` 与 inversion 的 `p.regular_tight` 供给前一文件的全部实际输入，`h.inward_transfer hα hg p` 对任意真实 Track 成立。`FixedArmLimit.inward_family hμ hR hα` 直接提供 Model/AngularEndpoint 的 hi。已通知主端。此处分支两种额外切口输入均已消去，尚无独立整库或题面核验结果。

## 解析方程降元

2026-12-15 14:30 UTC。Lacia 按 [APPROX](../APPROX.md) 的靶维数归纳负责 Artin 逼近的正则部分。路径均在 `output/UniqueCFT/Analysis/Rigidity/Approx`，上游模块由相关组负责。下列分支均留在工作树，未合并。

* `Eliminate` 与 `Residual` 严过，给任意零特征整环取代后的最低次多项式，对有限多项式族使用同一首系数幂伪除，剩下全部非零系数属于低维核。因此在新解处只须首系数非零和低维方程成立，就可恢复全部方程。`Polynomial` 严过，给复收敛幂级数子代数上的 `descend_poly`。
* `Resolution`、`Adjoin`、`Extend`、`Coordinates` 严过。使用 `Triangular` 与 `Resolution` 记录新变量、三角方程、非零对角、恢复原变量的收敛映射以及单个非零乘子。加入末变量仅改变最后一行，坐标剪切和重排只改变恢复映射。
* 14:32 UTC 补记，`Resolve` 与 `Recover` 均严格通过。`Approx.resolve F Z hf hz hr` 产生任意有限收敛系统的三角解。先将非零方程在末变量方向正则化，将该方程的首一因子与其他余式一起送入伪除，保证所有原方程都能恢复。`Approx.approximation_of_triangular h` 把三角系统任意阶的收敛逼近提升到 `Approximation τ`。主端负责三角逼近的源维数归纳，其他端负责多项式有参逼近与物理代入。

## 一般解析梯度

2026-12-15 14:44 UTC 已严过 `Analysis/Rigidity/Gradient/{Polynomial,Adapted,Coordinates,Formal,Descent}`。幂级数 h 的任意特征零剩余域读出先在其核用 Weierstrass 和剪切归纳，确定剩余映射单射且有限 jet 上能作自由系数的子环。弧在该子环为常数，便可将任意幂级数按特殊关系的足够大幂取余，严格施用有限 jet 的链式法。若 h 在分式图 R[∂h/h] 仍非单位，由 finite_mixing 的正规化与 hankel 的系数截面取得分离最高项的 jet，其导数恒为零，与最高项非零矛盾。主端从单位得 Jacobian 理想多一幂，故 `Gradient.formal_gradient hz`。接 scale、euclidean、主端的 Artin 逼近和真实范数读出给任意有限维 `Rigidity.gradient_analytic ha hz` 和 `Descent.of_analytic hv hz ha`，无需有限秩上限。未合并、未独立公理审计或 Comparator 检查。已通知主端、harmonic、coulomb。

主端另请思考任意长度的单边速度选择或替代原函数构造，尚无成立结论。

## 对数速度

2026-12-15 15:46 UTC。Lacia 严检通过 `Analysis/Rigidity/Velocity/{Barrier,CircuitTurn,CircuitAllowance,ProjectEdgeBound,ProjectEdge}`。全部在工作树，未合并。其余组负责的上游以各自记录及当前磁盘为准。

* `Barrier.speed` 从标量函数在位置、动量方向上的单调推出任意有限链速度。`reference_work` 和 `Allowance.affordable` 给对偶流的逐包一阶矩估计。通用锐角分解已被 locality 的二维螺旋反例排除，逐包参考矩费用上界仍无完整构造。若主线打通则无须使用这三文件。
* 当前优先的另一条路线由各端合做 Grove、Project、Tariff。Lacia 给 `Velocity.Pass.curve_edge hq hR hδ hε ht hp hx hy hFx hFy hd hbound`，仅在两端正能量时使用。在较大的端点能量处取共同插值，另一端移动的费用由 Lipschitz 条件和第一层误差付清，适配 Tariff.short。已通知 landing 和主端。此处未作独立整库、公理或 Comparator 核验。

15:50 UTC 已严检 `Analysis/Rigidity/Chain/TariffBound`，用最短正收益路径在对应紧集上的极值、逐边排除长弦及短弦一阶严格改进，闭合所有有限长度路径。`Chain.Tariff.bound (E := E) hβ hε hK` 给统一 r，施加 S 上的非负性、连续性、范数界、模差界及 Decrease 后得到指定 ε 的 WeakPrimitive。已告主端。所需对数边估计 `curve_edge` 正好只用两个非零端点，短弦条件足以保证。
