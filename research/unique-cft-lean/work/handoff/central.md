# central 交接

本轮未提交，文件在 `output/UniqueCFT/`，各组入口及核验见下。当前优先任务是 `20261214-fixed-point-subtraction/work/sectorcut.md` (2)。已通知 scale、geometry_gap、gaussian 和 parent。此处的强极限与四角传递是一般代数结果，实际场的张量与几何输入须分别供应。

## 下一声明

在 `Conformal/Modular/Sector/Arm.lean` 导入同目录 `Matrix`、`Pair`，`Entropy.Pulse.{Moving,DiskReserve,Platform}`，`Entropy.WordIntrinsic`。目标 `opening_of_arms`，由固定 R、L 上两翼子代数 Lⱼ、Rⱼ 分别包含于 `constantArm R L (k j) false/true` 的代数、各自 Approximable、`Pulse.info` 实际臂增益趋零及四个模群强收敛，推出 `opening G R F r`。已有 `Modular.Sector.converging_ratio` 自动构造有限矩阵、选子列、处理几乎处处模时间，输入为 `Table.Frame`、共用内外循环测试、`chargeAt` 趋零及四个 `Converges`。P 取原盘，内区用 P。由 `CompactTests.toInterior` 配合 `disk_rim`、`disk_exterior` 获 `Interior Ω P`。Q 取 P 与一翼的 join，X 取另一翼，用 `Approximable.join_of_apart`，`chargeAt_le_of_interval`、`chargeAt_mono` 与 `FiniteChain.symmetric` 处理截短和换侧。共用外区可选 |v|<R、|q|<R、|x|>3(R+2L)，臂横坐标用 |k|R<1 控制，纵向用与 u=±R 两端点类空的乘积比较控制。

## 未闭合项

- `Conformal.Modular.Sector.Four.four` 的实际名字为 `UniqueCFT.Modular.Sector.four K core hc ht h hr`。仅剩 `core : DiskLaw G` 的几何实现。已证 `diskLaw_of_opening`，对每一个固定无量纲 F，`Fits 1 1 0 F` 与 `Trimmed 1 1 0 F` 下只需几乎处处 R>0 的单个 `opening G R F r`。任意角度中心、纵向比例、非紧支改动、例外半径均已消去。
- 真正难点是四个 `Converges`。固定 R，`a=2R`，`s=R+u`。对 Pulse 中 `(q,x,u)` 先作半转再沿时间平移 R 得 `(-s,-x,R-q)`，左右互换。真实翼为 `a/(1+y²)<s<a/F(y)`，其中 y 是变换后的横坐标除以 s。扫过参数为 `(|x|-√(s(a−s)))/(1+k(s−R))`。紧支保证可固定 L。取片的开发展代数，证明内盖可用 `Slice`、`FromHorizontal.propagate` 及圆弧补缝，外盖可用小时间平移和任意同比放大的目标锥，`local_sandwich`、`countable_jump` 消去几乎处处半径。参考 `Geometry.Pulse.{ArmSlice,ArmCausal,SlicePropagation}`，`Conformal.Modular.Table.{Physical,Tube,Jump}`。目前这些几何步骤未写。实际臂费趋零参考 `Entropy.Pulse.Row.vanishing_of_tests`，需保证速度趋于 1/R、逐项有限后从 toReal 恢复 ENNReal。
- 压力 `Conformal.Pressure.gap_law` 需真实 `Transfer.Realization`、平面记录、盘与真空识别、`CutData K.system`。此处没有无条件总定理。完整链、外部依赖一致性及整个工程未全编。

## 未合并文件与核验

下列文件组均按源文件增量 `./check UniqueCFT/...lean -DwarningAsError=true` 通过。无新增公理、占位证明、题面导入。未作全量构建。其他 agent 在同工作树交叉接入，部分上游后来由协作者调整，仍需最终合流复检。

- `Geometry/Sector/{Region,Corners,Bounds,Trim,Exhaustion,Boost,Radius,Comparison,Pair}`，`Conformal/Modular/Sector/{Exhaustion,Transport,Four,Matrix,Pair}`。最后通过的是 Pair。Shift、Strong、TiltLimit 等由同事供给。四个角按 11、01、10、00 排列，`Identity` 用乘法参数 r>0 的 `boostAt` 与群逆。尚未单独跑这部分的公理审计。
- `Entropy/Word*.lean`（包括回文交换、网信息律、purifies、SequenceTransfer 等），`Conformal/WordVacuum.lean`，`Entropy/Pulse/{Cuts,Reserve,DiskReserve,ArmReserve,Quadratic,Rim,RimEstimate}`。内部证明 `PulseWord.Locality.block_eq_periods`、`Path.contact_net`，`vacuum hΩ` 合流 FiniteChain、Purifies、Modular。WordDiagonal 另有 sweep 改动。
- `Entropy/Pressure/{Secant,Envelope,Ray,Additive,Slope,Mixed,Bracket,Measured,Family,Haar,Translation,Packing,Density,Window}`，`Conformal/Pressure/{Orbit/Shared,Orbit/Bounded,Profile,Representative,Chord,Successive,Regular,Square,Lattice}`，`Lattice/PressureWindow`。核心合流 `regular_information`、`profile_charge_mixed`、`family_at_zero`、`gap_law`。Packing 的 Direction.sum 后由 hankel 改为 Direction.sum_all。
- `../draft/Word{All,Check,Eval,Pressure,Probe}.lean` 已用于关键声明的增量检查。既往 #print axioms 所查结果仅 propext、Classical.choice、Quot.sound，未囊括所有后来增量。

本组最后后台均已收妥。

## 2026-12-15 12:19 UTC

接续后已证明真实四角条件。由完整双臂速率，在共同有限长度、变速参数和同一严格片上同时夹逼四个目标锥，使用子翼增益不超过整臂增益和矩阵四角传递，得单次打开恒等。物理结论为 `GNS.completed_diskLaw hμ hR hs hz`，hs 为 GNS.TrialRows，hz 为实际条带 NetSaturation。对平衡切线直接用 `BalancedTangent.diskLaw h hR hα ha hs`，只余共同试验行。
 
- 本人新建 `Geometry/Sector/{Reserve,Wing,WingLength,WingCapture}`、`Conformal/Modular/Sector/{Arm,Disk}`、`Model/DiskLaw`。由 compact_orbit 供应速度、换框与整图，gaussian 供应代数传播和翼逼近，orbit 供应外盖及强极限装配，scale 供应内盖。以上均通过单文件严格增量编译。独立 `../draft/CentralDisk.lean` 审计 19 个定理及 15,847 个导入，未见非标准公理与 Challenge、Reference。尚未做全量构建或 Comparator。
- 下一任务为 Möbius 的实际场实现，与 orbit、scale 协同。

## 2026-12-15 13:02 UTC

后续新增文件同在 `output/UniqueCFT/`，未提交。已按逐 Lean 文件严格增量核验，未作全库和 Comparator。

- `Conformal/Kelvin/{Test,Jacobian,Moment,Plane,Net}` 与 `Entropy/Planar/{AETransport,AEReference,AEConjugate}`。取等共形场上的反演测试在避极情形实作，配极点零测和全阶磁矩换元。接 orbit 的随机场保测对合及 scale 的 Patch 得真空平面幺正反演 `Kelvin.net hμ hcf D`。
- `Conformal/Radial/{Space,Identify,Dilation,Strong,Reverse,Compression,Semigroup,Compact,Mode,Eigen,Spectrum,Vacuum}`，`Analysis/CompactBound/{Frame,Approximation,Multiplier,Threshold,Projection,Remainder}`。开单位球内外局部 L² 共用子空间作为球面，压缩伸缩给实 Hilbert 强连续半群。orbit 补 Markov 分隔及反演固定，ward 给正径隙上界。已严检 `S_selfAdjoint`、`S_positive`、`S_injective`、`S_frame`、`S_compact`、`mode_of_one`、`finite_levels`、`lowModes hμ hcf` 和 `Mode.constant`。任意 t≥0 同一有限组 d∈[0,3] 投影与剩余 ≤exp(-t(3+g))‖x‖，g>0；已交 orbit 的整胞求积。
- `../draft/CentralRadial.lean` 独立审计 26 个定理、14,341 个导入，枚举公理均在 propext、Classical.choice、Quot.sound 内，排除 Challenge 与 Reference。审计含 Kelvin.net 及 Radial.lowModes，未涵盖后来 Vacuum 和 Primary 系列。
- 接任物理互易性主责。接口 `Analysis/Rigidity/Reciprocal` 由 harmonic 给出 `Germ.Reciprocal M B`，B 在中心截面邻域解析，基点在中心方向正定，分块导数反对称配对被残差控制。基点磁场自身 Ward 不足。按同一 #13 尝试的 `work/rigidity.md` 中固定弧顺序。第一步 `rigidity-primary.md` 球面平移插入与无穷远配对，已严检 `Conformal/Radial/{Transmission,Insertion,InsertionLine,Descendant}`。由正时连续可微性和嵌套投影推出任意方向导数升高能级，解析延拓可改为有限次微分后指数上界。variation 负责低能奇偶排除，excursion 负责后验商和有限环，主端看弧判据与替代路线。

## 2026-12-15 13:57 UTC

刚性主线接完以下实内容。同在 `output/UniqueCFT/`，未提交、未整库重编。单文件 `./check ... -DwarningAsError=true` 通过。

- `Conformal/Radial/{Primary,PrimaryPair,Infinity,FactorGeometry,TwoPoles,FactorTest,FactorAction,FactorMotion,PrimaryTwo,PrimaryReflect,PrimaryKernel}`。初级态在无穷远配对对平移不变；两极点删除、带 Jacobian 的平移反演因式分解及 Kelvin 作用实装，故实原场两球代表满足 primary_two、scalar_two 的精确幂式，球内压缩态满足 primary_kernel 的两个 Householder 反射相乘式。variation 已由此给偶低能排除、立方不变推出旋转不变，及格上投影标记的 K33。
- `Analysis/CompactBound/Resolvent`，`Conformal/Radial/{Level,Essential,Reduced,Coordinate,CoordinateLimit,ShellEstimate,ShellSum,ShellSmooth,ShellPartial,ShellBox,Resolved,BoundedSeries,Recode,SeriesInverse,SeriesUnit}`。任意径向能级有限维和规范正交投影；实自伴紧半群在该级补空间的双侧逆有有界读数估计。无穷远坐标 HasCoordinate 在快速局域级数上与分解无关，低至 d≤N 消失蕴含半径 R 的截断预测在两倍球处有 C R^-N 衰减。对任意 G 加回标量项使其平滑，故校正后按原半径逐层作用即得有界快速局域的逆。
- `Model/Report/Null/{BaseMode,Section,CoarseEstimate,Coarse,RealMode}`。用同一真实反向条件算子 `coarse hi` 保持快速局域，接 sweep 的 `Null.coordinates_iff`、`predict_coordinate`、`coarse_coordinate` 与 orbit 的 `predict`。得到 `realMode hμ hcf h hs hk hf hL hr hn d` 对每个实际驻定报告的原文 (3)–(6)，U、G 分别为球面态给定报告后预测、约化非共振逆；类型定义是 `Lattice/Report/Null/Marker`。
- `Conformal/Radial/{DifferenceLine,DifferenceMode,Difference}`。对固定局部 L² 场读数，所有 k>d 阶平移差分的 d 层坐标严格为零。sweep 给 `Model/Report/Null/Difference` 实字母版本，compact_orbit 用有限环不可见提升逐层推广为 `Readout.fixed_difference`，因而不需原文 `rigidity-smooth.md` 的任意多层后验差分全估计。
- `Lattice/Report/Null/{LeadingShift,LeadingLayer,LeadingInvariant,LeadingEven}`。直接取最高可能非零的 k 阶差分，不用插值展开。其转移特征值乘 b^k 且反演符号乘 (−1)^k。已证以 3−k 层 parity 消去为输入的降阶定理 `Marker.even_invariant`。ding 给物理 `level_parity` 和 `section_spin`、`section_invert`；后者仍需真实协议对空间反演的约化等变。正在 `Model/Report/Null/LeadingGap` 接线，注意真实 level 上基变换实例钻石。最终量测 `M.Reciprocal` 尚需沿固定弧上全部中心方向的分离 Ward，不能由磁场共形或上面基点两球式直接宣称成立。
- `../draft/CentralPrimary.lean` 独立审计 29 个定理与 15,173 个导入，含 primary_kernel、cubic_two、Null.coordinates_iff、radialMode，只见标准三公理，未用 Challenge/Reference。尚未审计 realMode 及之后所有增量。未跑 Comparator。

## 2026-12-15 14:56 UTC

续做了从实际驻定报告得到沿弧标记和中心单射的物理证明。以下文件均在 `output/UniqueCFT/`，未提交，已逐源文件 `./check ... -DwarningAsError=true` 通过。依赖后来可能另有协作者改动，最后主端仍需整体验证。

- `Conformal/Radial/{Product,ProductState,ProductExchange,ProductRadius,ProductScale,ProductContinuous,ProductPole,ProductInversion}`。任意有限个真实偶标量主态的分离乘积，逐个因子利用球面外部配对更换半径，严格得到 `primaryProduct_eq`、`primaryValue_translate`、`primaryValue_scale`、`primaryValue_invert` 和连续性。`ProductLocal` 由 twopoint 补。
- `Lattice/Report/Null/{LeadingFiber,ProjectedShift,PowerRate,PowerBound,LeadingVacuum,ConstantFiber}`，`Lattice/Report/Arc/{PosteriorUnit,ProjectedDensity}`。实约化逆在有限环基变换下消除非所需的平移主项。对 d≤3 且 d>0，平移二阶 d=2 的真空例外通过将常数直线加到不可见空间解决。矩阵幂上盖 `power_decay` 和 `power_bound` 用于分离谱。
- `Conformal/Radial/SeriesInverse` 与 `Model/Report/Null/BaseMode` 保留旧接口，改以附加逐层上盖的同一约化逆代入。`Model/Report/Projection/PredictGauge`、`Model/Report/Null/{RealMode,LeadingGap,PhysicalShift,PhysicalMark,PhysicalUnit,EnergyMarker,EnergyShift,LowerGenerator,LowerGap,LowerShift,LowerTransport,DensityLower}`。实证 G 连续性，`posterior_marker_energy` 仅需相容的实底与系数能量、实际后验报告和中心律。低能量消去和三阶读数定点由 `LevelFamily.density_lower`、`density_three` 给出，使用的是同一活跃图表的标记、对称切线密度和其真实一步输运密度。`CubeChart` 上的真实弧装配由 reflection、sweep 处理。
- `Analysis/Scaling/Constant`、`Conformal/Radial/{Spectrum,AverageMap,FixedTable,FixedBlock}`、`Model/Report/Projection/{Center,CenterMotion,CenterLayer,CenterObserve,CenterInjective}`。低模群保留真实正交谱投影，归一体积系数是该层上的连续线性映射。固定观测的有限谱展开只可能来自能级三。用 `Primary.outer_shift`、有限字与快速稠密给 `center_translation`，利用 profiles 的 `symmetric_layers` 和 finite_mixing 的 `symmetric_reading` 得 `center_injective`，结论为固定立方对称方向的三阶投影读数零蕴含其仪器商像零。此处不依赖 `RealShift.lean`。最终强图表中心单射由 landing 串接。
- `../draft/CentralProduct.lean` 审计 28 定理及 15,570 导入；`../draft/CentralCoordinate.lean` 审计 18 定理及 16,285 导入，均未见 Challenge、Reference 或非标准公理。后者含 `center_injective`、`density_lower`、`density_three`。未作 Comparator。
- 新任务是 `rigidity-far.md` (2) 的多点真实核远端衰减。已严过 `Lattice/Report/Arc/Far/{Improved,Tail,TailGauge}`、`Lattice/Report/Profile/{TailMulti,ManyTail}`、`Analysis/Rigidity/Profile/RemotePower`。关键是 Baire 定理先把“逐测试存在严格余量”提升到共同余量，再以连续半范数控制内簇耗费、有限基组装多重线性范数。下一步 `Lattice/Report/Profile/{ManyRemote,MarkedTail}`、`Model/Report/Profile/OuterBound`、`Model/Report/Null/PairTail` 组合 full 的 `Scheme.remote`、orbit 的 `F.marked_decay` 和 `F.pair_fourth`，供 twopoint 的远端求积以及 variation 的 Ward.TailKernel。

## 2026-12-15 15:01 UTC

上述远端全接通。新增 `Lattice/Report/Profile/{ManyRemote,MarkedTail}`、`Model/Report/Profile/OuterBound`、`Model/Report/Null/PairTail` 均严过。实模型 `Profile.outer_bound G hq hc ht ho hℓ l he hS hδ` 对任意 e≥3 的最后槽整体（不要求全部槽偶）给 3+c 积分上盖。`F.pair_tail (ι := ι) G hq hp ho hspin hg hℓ` 对三阶标量给 `Ward.TailKernel` 即 4+c；orbit 接 `CubeChart.arc_tail` 与 `CubeChart.arc_outer_bound`。现进行 `Model/Report/Spatial/{ArcChannel,ArcExterior}`，把真实三阶固定关系、低级消失与 twopoint 的 `PairDiscard.lean` 代入 `ArcSample` 的外部分裂；合流由 sweep 与 variation 做。

## 2026-12-15 15:08 UTC

- 已严过 `Model/Report/Spatial/{ArcChannel,ArcExterior}`。用实弧插入 W 的真实比率、完整立方与自旋对称、真空去心，得末阶三能级标量投影就是全读数，所有低阶严格消去。结合 twopoint 的 `F.pair_discard`，在同一 `ArcSample` 网格上的外部求和给 `L.arc_exterior`，每个 d>0 按二层体积平均消去正高阶标记、留下 regulated 末槽插入。已交 sweep 与 variation。
- `../draft/CentralTail.lean` 审计 14 个定理和 16,638 个导入；`../draft/CentralExterior.lean` 审计 15 个定理和 16,853 个导入，含 `L.arc_exterior`、`L.arc_tail`、`L.arc_sample_limit`、`L.arc_density_lower`、`L.arc_frame_fixed`。均未见非标准公理或 Challenge、Reference。以上仅是单支核验，未跑 Comparator。
- 后续由 sweep、variation 负责 `ArcSplit`、`ArcAscent`，`L.relative` 在 `Spatial/ActualRelative`。主端统筹 `Chain.AnalyticMotion` 与 `Germ.control_of_mild`，三能级标量只知有限秩，无统一秩≤3 前件。所有文件保留未合并，未重置、未提交。

## 2026-12-15 15:49 UTC

- 已交实弧 Ward，磁盘上已有协作者的 `Model/Report/Spatial/{ArcAscent,ActualRelative}` 对象。亲自核验范围仍为前列各单文件及独立审计，未复验所有下游或 Comparator。
- 新增且本人严过 `Analysis/Rigidity/Velocity/{TransportOrder,CurrentOrder,CircuitEndpoint,CircuitPacket,CircuitResidual,CircuitVariation,CircuitResidualBound,CircuitAspect}`。正标量运费逐截面同向，标量截流可分为总权一的单、双原子包。向量包采用实一阶矩的残差收支，`weighted_work` 及 `abs_residual_le` 给有限价格。强条件 `Circuit.Acute` 一般不成立。二维取按 60° 转动、逐步乘 1/4 的总前缀流，原子为相邻前缀流之差，末尾归零；包前缀一旦为零便不能重启，末端有正权的包在每一转都需另有非零权，不能有统一大小上界。已通知主端，不使用这一路作无条件断言。
- 真正进展转到分枝树和下降链。新增且严过 `Analysis/Rigidity/Velocity/GroveClock.lean` 的 `clock_mem`、`clock_same`、`clock_gap`，由 euclidean 组树叶实线嵌入；`Analysis/Rigidity/Chain/TariffEdge.lean` 的 `Tariff.edge_derivative hS hK hc hd ho hs hx hy h hu hv`，在 t ↦ x−t•U、y−t•V 上求梯形积分导数，扣除两个端点后的绝对值至多 K(4+(K+1)c)(v(x)+v(y))‖y−x‖。上游振幅与 skew 由 geometry_gap 的 `TariffOscillation.relative` 给出，正式有限路径求和归 finite_mixing 的 `TariffWorkSum`。我自己的 `../draft/CentralTariffWork.lean` 是在任务重新分配时移出库的旧试稿，尚有 sum_range_succ 下的 HasDerivAt 函数展开和乘法结合次序问题，勿导入此稿。所有新增正式文件逐文件 `./check ... -DwarningAsError=true` 通过，以上最新一轮未额外做定理公理审计。
- 按主端指示本端停写，所有临时命令已收妥，文件均保留在本机未合并。下一步由主端将 `ActualRelative` 和 Tariff 势函数、图表能量与端值组合并核验完整主定理。
