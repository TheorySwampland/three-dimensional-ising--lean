# 共形变分与格点条件律

2026-12-15 10:30 UTC。主线与题面核验范围见[接力说明](../HANDOFF.md)。下列文件均位于 [UniqueCFT](../../output/UniqueCFT/)，以实际声明中的前件为准。

## 点核与有限变换

* [Infinitesimal](../../output/UniqueCFT/Conformal/Infinitesimal.lean) 与 [InfinitesimalTime](../../output/UniqueCFT/Conformal/InfinitesimalTime.lean) 定义特殊共形 Ward 及时间分量。由 [WardTime](../../output/UniqueCFT/Conformal/WardTime.lean) 的 `TimeWardIdentity.ward_identity` 沿正交变换、时间互异配置稠密性与导数连续性恢复全方向。正时间窗和严格排序的局部版本沿 `WardOrder`、`WardSimilarity`、`WardPatch` 读取。
* [Ward](../../output/UniqueCFT/Conformal/Ward.lean) 的 `WardIdentity.special_covariant` 用 `Flow` 和 `FlowWeight` 沿分母正的路径积分推有限特殊共形变换律。同场反演在 `Inversion`。另有 [PlanePositive](../../output/UniqueCFT/Analysis/PlanePositive.lean) 的 `PlanePositive.integral_nonneg`，供平面正定核积分使用。

## 单元到全域

* [Observation/Estimate](../../output/UniqueCFT/Observation/Estimate.lean) 合并逐格替换、普通和例外两类格、核心外环的幂次和。输入 `ControlledTable` 的构造依次看 `CellAnnulus`、`CellCore`、`CellMixing`、`CellTable`、`CellLimitTable` 与 `CellBudget`。变动微观概率空间用 `LimGridMoment`、`LimReplacement`、`LimDensity`。高斯噪声刷新见 `CellIndependence`。
* [Lattice/Observation/CellDecay](../../output/UniqueCFT/Lattice/Observation/CellDecay.lean) 用真实物理尺度的原格混合界推出 `PhysicalMixing.grid_limit`，普通格利用镜像奇额外一幂。局部二阶矩从 `CellSignal`、`CellReadout`、`CellBall` 读取。全偶站采样下的实际报告、截断、镜面对称与支撑合流见 [WardObservationEstimate](../../output/UniqueCFT/Conformal/WardObservationEstimate.lean) 的 `ChartBounds.estimates`。屏蔽与总体物理输入由 [观测分支](../OBSERVATION.md) 另载。

## 单片变形

* [Deformation/Estimate](../../output/UniqueCFT/Conformal/Deformation/Estimate.lean)、`WeightDerivative` 给特殊共形映射、磁权及其空间导数的参数差上盖。`PatchDerivative`、`Rescale`、[Buffer](../../output/UniqueCFT/Conformal/Deformation/Buffer.lean) 把累积截断插值送进 `Probe.Patch`。物理支撑半径 w，在原始观测宽度 r 的坐标下工作域半径为 4w/r，活动域半径为 2w/r。`PatchImage` 保留任意像域平移，实际采样取零平移。`DoseWeight` 给两端振幅绝对值至多 8 和变化至多 `patchCost`，真实格点单位另有 `cellScale`。
* [Stage](../../output/UniqueCFT/Conformal/Deformation/Stage.lean) 的 `regularStage` 对任何前缀和整个工作盒给双 Lipschitz 常数 2，`StageGrid` 接全局、局部及有限站覆盖。`DoseRange` 的 `layerDose_on_patch64` 用 k ≥ 128 覆盖距中心 64w 的所有近站。由 [SilentProfile](../../output/UniqueCFT/Conformal/Deformation/SilentProfile.lean) 得任意固定正内缩处的外部方向最终消失。
* [Experiment](../../output/UniqueCFT/Conformal/Deformation/Experiment.lean) 的 `boxExperiment` 把两个共同外部的模型和一份任意输入放在同一自由盒，得到真实 `Overlap.exteriorPrior` 和 `Overlap.inputLaw`。实际内积、路径与耗尽由其它模块接入。[PathExterior](../../output/UniqueCFT/Conformal/Deformation/PathExterior.lean) 的 `SpatialPath.step_of_patch` 消去逐网格盒极限、外部一致与静默，允许输入使用第二个像域。[PathLimit](../../output/UniqueCFT/Conformal/Deformation/PathLimit.lean) 的 `eventually_localReports` 与 `SpatialPath.gridLimit` 接真实格点近站剂量和作用距离。`PathChange` 的 `SpatialPath.step_of_limits` 仍需代入实际路径及参数，后续进展见共形观测交接。

## 核验与后续

从 [output](../../output/) 运行 `./check ../draft/WardGridCheck.lean -DwarningAsError=true`。本轮还用 `WardAmplitudeCheck`、`WardObservationCheck`、`WardCheck` 与 `WardDeformationCheck` 核验主要入口。所查声明只依赖 propext、Classical.choice、Quot.sound。各文件通过增量验证，统一构建与 Comparator 由主会话负责。

## 平面条件律

[OddsTable](../../output/UniqueCFT/Lattice/Strip/Window/OddsTable.lean) 与 `OddsPlane` 保留任意附加钉扎，对相交记录及全零行也不作除法。由 [Odds](../../output/UniqueCFT/Lattice/Strip/Window/Odds.lean) 的 `Likelihood.exists_ratio_bound` 得到有界近块与正距远块的真无限体积条件密度双向界。常数与钉扎、格距及远块大小无关。`OddsKernel`、`OddsLimit` 接单样本下的原平面核及正极限，后者需 `TestsVanish`。

[OddsAnnulus](../../output/UniqueCFT/Lattice/Strip/Window/OddsAnnulus.lean) 沿格点坐标系内固定正方形的内边剔带，给四个记录的 `Transfer.RadialGap`。另一版 `OddsSquare` 允许内记录暂时为空，直接构造整数分离盒。`OddsPiece` 以固定小格有限覆盖，`OddsComposite` 将每个先前小格加入条件记录，沿共同子列合成。`OddsRegion`、`OddsEdges`、`OddsTrace` 对边界上任意选择与趋零扰动稳定。由 [OddsRegular](../../output/UniqueCFT/Lattice/Strip/Window/OddsRegular.lean) 的 `RegularRecord.ratio_and_bounds` 得到有界三块的 `AlongRatio` 与统一上下界。这里仍须实际磁切线耦合。无界外片由 `Germ.Exhausts` 对接。

## 算子

[PolarRange](../../output/UniqueCFT/Entropy/Planar/Basis/PolarRange.lean) 使用 `CFC.abs` 与 `LinearMap.extendOfIsometry`，在模的值域闭包上延拓等距映射，在核上取零。[Polar](../../output/UniqueCFT/Entropy/Planar/Basis/Polar.lean) 的 `Planar.exists_polar` 给所在 von Neumann 代数内的部分等距及其左右零化条件。[Projection](../../output/UniqueCFT/Entropy/Planar/Basis/Projection.lean) 的 `projectionJoin_mem`、`tendsto_projectionJoin` 给有向单调投影网的强极限。额外审计脚本为 `../draft/WardPolarCheck.lean` 和 `../draft/WardProjectionCheck.lean`。

## 外域记录

2026-12-15 10:42 UTC。[OddsPatch](../../output/UniqueCFT/Lattice/Strip/Window/OddsPatch.lean) 给真实有界 Patch 的核、环、窗口、截断外域采样。[OddsGerm](../../output/UniqueCFT/Lattice/Strip/Window/OddsGerm.lean) 标识前三个 GermLimit。[OddsExterior](../../output/UniqueCFT/Lattice/Strip/Window/OddsExterior.lean) 消去外域有界要求，任意穷竭下得到外域 GermLimit、四核切割及 AlongRatio 和统一双向界。截断盒暂时未覆盖窗口也适用。另有 OddsShift 适配平面坐标系。上述八个主要入口均经 `../draft/WardOddsCheck.lean` 审计，依赖公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。

## 正热边值

[PlaneBoundary](../../output/UniqueCFT/Conformal/Domain/PlaneBoundary.lean) 在原 Wightman 重构空间给 `Wick.word_boundary` 的强向量极限及 `Wick.boundary` 的矩阵元。输入是实际子列、该场的 Wightman 重构和同一面读数的 `Estimate`、`Trace`。原格马氏分离已由 `Conformal.Spectrum.Actual` 接入。这条推导不预设伸缩律。与 `TraceEstimate` 共同导入并代入 `(D.estimate hR)`、`D.trace` 的实际检查见 `../draft/WardPlaneBoundaryCheck.lean`，所审八个入口只含三项标准公理。

* `PlaneBoundaryProjection`、`PlaneBoundaryRecord` 用乘法图的有界截断及反射条件独立处理未有界面磁插入。
* `PlaneBoundaryIntegral` 在完备局部凸空间中用闭凸包紧性及有限交得到弱积分。频率代表选取见 [PlaneBoundaryExtension](../../output/UniqueCFT/Conformal/Domain/PlaneBoundaryExtension.lean)，两条能量轴是总能量与尾和，负能量轴任取光滑延拓。
* `PlaneBoundaryLaplace`、`PlaneBoundaryReal` 由 conformal_gap 供给同一插入的欧氏时间与实时间积分公式。两侧固定正热间隔下，先用 `PlaneBoundaryEuclidean` 在有序词上取薄层极限，继而由 `PlaneBoundarySymmetry` 的实时间弱等式和测试函数局部化得到逐时对称性。移到另一侧后仅用有序词全性即可扩到所有联合测试。
* [PlaneBoundaryLimit](../../output/UniqueCFT/Conformal/Domain/PlaneBoundaryLimit.lean) 分两步消去左右热间隔。右侧的 Schwartz 极限保留负能量截断；它与原测试在正能量锥上的值一致，已经足够。

## 单点到全词

2026-12-15 11:22 UTC。[HeatTranslation](../../output/UniqueCFT/Conformal/Magnetic/HeatTranslation.lean) 给 `Wick.identification_spatial`，把空间真平移送到初始平面的测度保持拉回。与 `HeatSpatial`、[HeatSpacetime](../../output/UniqueCFT/Conformal/Magnetic/HeatSpacetime.lean) 合成得到 `Magnetic.heatedPoint P hμ hK hR`，即实时间测试单场真空向量加正热后等于加热磁点真平移的三维积分。由 [HeatDilation](../../output/UniqueCFT/Conformal/Magnetic/HeatDilation.lean) 取强边值，`Magnetic.heat_scale_one` 将点向量的 (4) 送到紧支单场的 (5)。`Diamond.scaleTest Δ s f` 已含坐标体积因子，值为 `Real.exp (s * (Δ-3)) * f (Real.exp (-s) • x)`。

[HeatPreserves](../../output/UniqueCFT/Conformal/Magnetic/HeatPreserves.lean) 的 `Magnetic.heat_scale_preserves P hμ hK hR hM hc ht hv hs ho s` 给全部实 Schwartz 词的 Wightman 不变性，`heat_scale_word` 给逐词的向量等式。允许外加代数 M 包含磁网未来锥代数。所需几何输入为 M 的交换代数循环、V(s) 实现平移伸缩、固定真空并保持 M，另需磁点 (4)。由 [HeatCone](../../output/UniqueCFT/Conformal/Magnetic/HeatCone.lean) 先取 M 所有向过去平移的交，得到 M 内仍含磁未来锥并具有时间单边稳定性的代数，再用 variation 的 `FutureScale`。未另行假定 M 本身的时间半群稳定。`../draft/WardHeatCheck.lean` 审计上述七项入口只含三项标准公理。

## 带帽直条的单窗上界

[Model/Isolated](../../output/UniqueCFT/Model/Isolated.lean) 的 `h.exists_isolated hR hα ha` 给完成网几乎每个半径上的 [BoundAt](../../output/UniqueCFT/Entropy/Isolated/Bound.lean)，可对同一半径任取长度、左右留白和浅窗深度。`h.isolated_cost hR hα ha`、`h.thin_control hR hα ha` 直接给 `IsolatedCost` 与 `ThinControl`。这里 h 是实际 `BalancedTangent`，hR 是该场的 Wightman 重构，另取 0 < α < 1/2。所用常数来自原格 `planeStripGap_uniform`。为接更多尺度估计，`h.reconstructed_isolated hR hα ha hc` 接受任意已给的 `hc : Isolated.StripConstant ν C`。本组只证明单窗熵估计，未据此单独获得 CFT 唯一性。

### 直接在原格删除

这一版把 `20261214-fixed-point-subtraction/work/isolated.md` 的 (4)–(9) 改成有限集合的不等式。记 Δ(A,X) 为原格平均熵 S(A)−S(A∖X)。令 A 为宽 2R、直段长 L 的圆头条，X 在深度 e 的浅窗内，分别留出 m 和 d，0 < m ≤ d，2Re < m²。B 可为上半面中任何包含 X、与前段浅窗不相交的有界窗。主估计 [LatticeBound](../../output/UniqueCFT/Entropy/Isolated/LatticeBound.lean) 的 `eraseCost_bound` 是
```
Δ(A,X) − Δ(B,X) ≤ L (contactRate S R + stripGap S (2R−e)).
```

* 以 L 为周期沿横向放置 n 份。每份 X 不碰其余圆头条，删除后相邻前缀的交仍恰为圆盘。用次模性合并，得到 nΔ(A,X) 不超过全条删除费加合并损失。直扫超额的上界把损失压到 nL contactRate。此处用 [LatticeMerge](../../output/UniqueCFT/Entropy/Isolated/LatticeMerge.lean) 和 [LatticeCap](../../output/UniqueCFT/Entropy/Isolated/LatticeCap.lean)。
* 取固定高度、两端各多出固定长度的矩形 U，覆盖 n 份 B。按次序删除，后面的 B 均不碰已删标记，故 U 的删除费不超过 nΔ(B,X)。将全条缩到内接矩形，再把删除标记放大至整段浅带。两次单调性都直接来自次模性。现在差额只含四个矩形熵，除以 n 让长度趋于无穷，按 [StripRate](../../output/UniqueCFT/Entropy/Isolated/StripRate.lean) 费用至多 L stripGap S (2R−e)。这几步在每个固定格距先完成，绕开无界带对偶、带历史的交与双色删除。
* [Lattice/Isolated/Transfer](../../output/UniqueCFT/Lattice/Isolated/Transfer.lean) 通过分离试验转移删除费之差。[Buffered](../../output/UniqueCFT/Entropy/Isolated/Buffered.lean) 保持两个格点窗口的底边相同。对较小半径 S < R，把连续端的 R 头条及其正项测试一起下移 R−S。两条的盘心重合，严格留出正边距，向下平移由刚性协变消去。负项允许较大测试和较小排除窗，用连续性和矩阵穷尽恢复原片。取费用图像的左聚点恢复半径。只排除零测集，与测试及长度无关。

### 离心伸展与求和

[Enlargement](../../output/UniqueCFT/Entropy/Isolated/Enlargement.lean) 先固定首次半径 R，将长度加倍。随后第 n 档的半径、长度、左右留白依次为 4^n R、2·2^n L、2^n m、3·2^n m，头条左端点为 m−2^n m。原浅窗仍包含在当前测试片内，而当前浅窗的过去在下一枚圆头条外。因此每一步取 B 为下一枚头条均符合原格估计。用 [Budget](../../output/UniqueCFT/Entropy/Isolated/Budget.lean) 对同一矩阵测试作望远镜求和，圆头条逐步穷尽上半面，最后才取矩阵上确界。[Model/IsolatedBudget](../../output/UniqueCFT/Model/IsolatedBudget.lean) 以同一选定轨道的 `contactEnvelope` 与可和的 `radiusFee` 得到 (11) 所需的有限上盖，再以 [PhysicalIsolated](../../output/UniqueCFT/Model/PhysicalIsolated.lean) 搬到完成网。

由 output 运行 `./check ../draft/WardIsolatedCheck.lean -DwarningAsError=true`，上述八个关键声明均只依赖 propext、Classical.choice、Quot.sound。参与的原格删除、矩形熵率、试验转移、成本选点和物理网搬运由对应分组交叉核验。

## 本轮格点与刚性

2026-12-15 15:53 UTC。主端通知本组结束 Lean 写入，进入总核验。本轮 Lacia 在 `output/UniqueCFT` 下新增或接续下列文件，尚未提交合并。除另注外均逐文件用 `./check UniqueCFT/…lean -DwarningAsError=true` 严检成功。这里只报告分文件增量检查，未跑联合公理审计、Comparator 或整库构建，不能据此判定原题通过。未修改题面、上游及其他工作单元。项目缓存保留原位。

* `Geometry/Crown/Sweep{Scale,Chart,Jacobian}`、`Entropy/Inner/Crown/Sweep{Frame,Nest,Top,Order,Clock,Gain,Root,}`。固定 X 的真实圆角扫动与卡口，`Geometry.Crown.Layout.Track.seam_integral` 给缝损失积分的 8 n² 倍采样 CMI 界，已交 full。
* `Entropy/Loop/Fillet/{Parallel,Vertical,Tangent,Curve,Derivative,Regular,Track,Core,CoreFinite,CoreLimit}`。真实圆弧速度、导数、可测及整段界，`Fillet.plateau_s`、`plateau_b`，`Path.core_limit` 允许任意三向矩形穷尽。交 excursion。
* `Conformal/Radial/{Bound,Event,Smooth}`。实际极限律正距双侧事件界与 `Radial.smooth_inside` 的 L²→L∞ 控制，未假设共形性。交 central。
* `Entropy/Curve/{Pin,PinAverage,PinChain,Gate,GateClip,GateFinite,Control,ReadTail,Exterior,Truncation,ExteriorPair,FarPair}`、`Lattice/Curve/{Decomposition,GateFee,GateSample,BridgeBound,BridgeExterior,Tail,ReadTail,PairTail,PairLimit}`、`Model/Loop/{ExteriorRead,Deep,DeepTransfer,FarGeometry,GateFar}`。任意预钉扎的真实格端费用、两轮切片、翻面对偶、无限余域截断和条件记录传递，含空片及无界深槽的 `FixedArmLimit.deep_transfer`、`restore_far`。交 gaussian、finite_mixing、law、locality 等。原 Entropy/Curve/Bridge 已前移到 Lattice/Curve/Decomposition 以消除反向依赖，旧缓存未清理。Gate、GateFinite 后经 twopoint 接手调整 Opens.deep 允许预记录贴边，后续复检由该端负责。
* `Geometry/Kelvin/{Quadratic,Curvature,Guard,Orientation}`、`Lattice/Curve/{Convex,GuardArm,InversionSeam}`。真实切口二次曲率、护翼、符号方向和缝的曲线覆盖，交 law、twopoint。
* `Entropy/Repair/{LowerDisk,BackPlace,BackCover,BackFill,BentWindow}`、`Entropy/Repair/Warp/{Reading,Truncate}`、`Lattice/Loop/Splice/Warp`。经 conformal_gap 同意改 `Entropy/Splice/Inward/Sample` 保留原接口另加 Place.reading_of_bound。完成下部同号盘与 q 回坐标补片，`Repair.Warp.exchange_bound` 在共同尾部截断后统一给双翼费用，交主端和 reflection。另严过单独备线 `Entropy/Roll/LinearOuter` 的 Run.price_limit，后按主端指示不再沿四弧积分方案推进。
* `Lattice/Report/Arc/Separation/{Scale,Envelope,Rows,Upgrade,Finite,Mass,Tower,Local,Trim,Spatial,Position,Radius,Compare,Pair,Average,Cases,Large,Small,Connected,Bundle,Collective,Profile}` 与 `Lattice/Report/Arc/Far/Profile{Sample,Direction,High,Drift}`。后验两点及任意多标记乘积分离的每阶快降，有限盒、无限格、逐系数半范数，含 `finite_pair`、`pair_shift`、`many`。任意高纯方向差分及缩放误差的统一位置指数，交 sweep、full、central、geometry_gap。Summable 属 sweep。
* `Lattice/Report/Arc/Output/{Relabel,Step,Consistent}`、`Model/Report/JetOutput`。真实有限环的原点比增量及一致性与空间翻号对称保持，`JetChart.raw_admissible` 交 classification、excursion。
* `Analysis/Rigidity/Ward/{ScalarSlot,ScalarExtension,InnerOrder}`、`Lattice/Report/Profile/{ManyScalar,WardExtend}`、`Lattice/Report/Arc/WardExtension`。有限环各槽线性、Ward 扩标量、双边幂递推，`WardFor.extend` 交 inversion，`Order.inner` 已接入 SlotGrowth。
* `Lattice/Report/Arc/Far/{UniformFramed,UniformNorm}`。从 Framed.remainder 经一致有界得任意扩大谱截断下移动插入的实值及有限维范数总界，已用于 NearEstimate。
* `Model/Report/Null/{PairFrame,PairRegular,PairOuter,PairLegs,PairIntegral}`、`Model/Report/Spatial/ArcRegular`。能级三标量子空间包含与全框架转移、有限多点每槽、连续核、外部积分的精确压缩，`F.pair_integral` 用完整高能尾积分性逐坐标合流，交 twopoint、variation、sweep、central。
* `Analysis/Rigidity/Profile/Translation`、`Lattice/Report/Profile/Stationary`、`Model/Report/Null/PairStationary`。任意移动网格点逼近、真实标记核的平移和任意重排序不变性。
* `Analysis/Rigidity/Profile/Motion`、`Lattice/Report/{Arc/MeanRelabel,Profile/MarkedMotion}`、`Model/Report/{Null/PairMirror,Spatial/ArcMotion}`。真实标量核的立方反射协变，含消去局域零标记与移动细网格。
* `Analysis/Rigidity/Velocity/Circuit{Abel,Cuts,AbelTest,ProjectionLoss,ProjectionRow,ProjectionCut,ProjectionClip,ProjectionGap,ProjectionPrice,ProjectionShell,ProjectionSpeed,ProjectionObstruction}`。稀疏流的正前缀归一和 Jensen 负投影熵判据，含 `Shell.Resolution.log_le`、`ProjectionBound.mild` 及 `projection_obstruction`。这条备线仍需负投影聚集界。CircuitTest 属 sweep，CircuitEntropy 属他端，前述两项均已移至独立文件避免覆盖。
* `Analysis/Rigidity/Chain/TariffRise` 给 `Tariff.abs_rise` 解析方向变化的严格增益，已交 orbit。
本组无在跑检查，所列源码和缓存均保留。主线已采用 `TariffRise → TariffImprove → TariffBound → TariffLocal → WeakRelative → ChartFinal`，无须把 Circuit 备线的额外判据作为物理输入。若整体验证发现失配，请先按首个报错文件和实际依赖增量复查。总定理、公理审计和 Comparator 的最终状态以主端核验记录为准。
