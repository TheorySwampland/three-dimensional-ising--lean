# 角势与唯一性选择

Lacia 负责 excursion，2026-12-15 12:02 UTC 停写交接。全部工作位于本单元，未提交，未改上游。没有自有后台任务。

## 已验证入口

- `output/UniqueCFT/Model/AngularRadius.lean` 的 `AngularInput.of_radius` 是最新汇总。读 `AngularTable`、`AngularLift`、`AngularInput`、`AngularSelection` 接下游。协调者已将最终共形组装移入 `Model/Conclusion.lean`。这些定理带前件，尚不能无条件推出唯一 CFT。
- `Lattice/Mutual/Exterior.lean` 的 `planeExteriorDecay ν` 和 `Lattice/Half/Bound.lean` 的 `planeHalfBound ν` 是无额外前件的格点结果。半盘估计用双尖端分层、有限切除与前后同序扫描，界含一个对数。它不直接给出连续网的浅窗费用。
- `Lattice/Loop/Force.lean` 接 `planeForceControl` 与 `planeShoulderBalance`。`Entropy/Loop/ForceStraight.lean`、`ForceSupport.lean`、`ForceReflection.lean`、`ForceDeficit.lean` 分别给单楔包含直臂、支撑描述、角反射和负项折半。
- `Lattice/Loop/ForceAnnulus.lean` 的 `FarArmBound` 是 arc (BO) 的原格条件。扇区下沿 b 用 [θ/2,θ) 上均匀律 2/θ，固定 b 作常量平移 θ−b^(13/12)/100，利用 sin θ / θ 单调和重叠长度得无主项系数损失的 (BX)。见 `Selection/PotentialSector*.lean`。`ForceSoloBand` 交给 inversion 用于端值。`ForceVariation`、`ForceRadial`、`ForceSaved`、`ForceParameter` 接 (BW)、fillet (7)、transport (2) 与 (3)。`FilletBudget` 只有参数选择和条带上界。
- `Selection/Window.lean`、`Excursion.lean`、`Potential{,Endpoint,Equality}.lean` 实现偏离与收尾，允许任意晚的有界点。`PotentialGreen` 等用核的 Green 恒等式作原时间测试。`PotentialSquare` 等只需几乎处处逐切片绝对连续。`PotentialProbe`、`PotentialCombine` 汇集端值对比和增益。

## 末次增量和下一声明

最近已严检 `Selection/PotentialUniform.lean`、`PotentialMixture.lean`、`PotentialPrimitive.lean`。前两者给 `AngleReading.mixture`，把幂角表写成按工作密度混合均匀角表。第三个给 `RadiusDerivatives.of_primitive`，从区间增量恢复绝对连续和几乎处处导数。三者尚未接 `Lattice/Loop/ForceSaved.lean` 的 `RadiusIdentity`。

下一声明宜在 `Selection/PotentialPrimitiveIntegral.lean` 给任意 σ 有限参数律 μ 的 Fubini 引理。设 G,U 为联合可测的 μ×Ioc a b 上实函数，G≤U，U 绝对可积。若 G 的每条截线几乎处处可积且截线积分为两个 μ 可积端值 B−A，则 G 联合绝对可积且 ∫B−∫A=∫x∫ω G。对 U−G 用 integrable_prod_iff 即可。此法无需单独估计有号负项的全时间增长。

随后在 `Lattice/Loop/ForceBox.lean` 写单个未平滑开角的格点输入。记 box β x y 为 ∫w∈(0,1] loopProfile (planeEntropy ν) (planeForce ν) (x,y) (β*w)，G β x y 为 π/2 * WingMotion.freeSlope (planeEntropy ν) β x 加 π * Shoulder.payment (planeEntropy ν) (exp x) (exp y) β。要求 β∈(0,η]、x₁≤x₂ 时 G 在 (x₁,x₂] 可积且 box β x₂ y − box β x₁ y = ∫x G β x y。这是 fillet (5)–(6) 的有限增量形式，仍待真实格点证明。按工作密度混合后，再按时间核混合，各用一次前述 Fubini 引理。上盖用 `freeSlope_upper` 的二倍 straightLog 及 `Shoulder.payment_bound` 和 `ForceControl.upper` 的二次对数界。用 `Weighted.local_joint`、`weightedKernel_integrable`、`FarArmBound.average`、`free_bounds` 保证时间积分。最后由 `RadiusDerivatives.of_primitive` 和 `Shoulder.Balance.symmetric` 得两坐标的 `RadiusIdentity`。

## 未闭合项

1. `Entropy/Loop/ForceTable.lean` 等的 `Step.Torque`、`Step.LargeHeights`、`Shoulder.Translation`、`Shoulder.ContactTorque` 仍需在实际格点上证明。
2. `FarArmBound` 仍需 arc (BO) 高柱与远端比较。`RadiusIdentity` 需要上述真实圆角变分。`Lattice/Loop/ForceTest.lean` 的 `Calibrated` 仍需 20261215-unique-cft/work/fillet.md (4) 的固定角带局部替代。
3. 参数必须同步使 `FilletBudget`、`Reserve`、`errorCost` 小性成立。磁切线 `UniformTables`、`PolygonLoss`、`PolygonMean` 和下游端值、刚性由其它分支衔接。不能把带这些参数的汇总当作完成。

## 文件及核验

本分支的未合并路径相对 `output/UniqueCFT/` 为 `Selection/{Window,Excursion,Potential*}.lean`、`Entropy/{Mutual/Exterior*,Half/*,Loop/Force*}.lean`、`Lattice/{Mutual/Exterior,Half/*,Loop/Force*,Loop/Band,Loop/Partial,Loop/Transport}.lean`、`Model/Angular{Selection,Input,Lift,Table,Radius}.lean`，另有 `draft/ExcursionCheck.lean`。共享工作树以当前内容为准，勿反向覆盖他人对 AngularSelection 的移项。

编写的模块逐一用 `output/./check UniqueCFT/...lean -DwarningAsError=true` 检查，末次 AngularRadius、PotentialMixture 和 PotentialPrimitive 均通过。草稿 ExcursionCheck 只对早期 13 项做过 #print axioms，只有 propext、Classical.choice、Quot.sound。未做最新全树重检、Lake 全构建、整链公理检查或 Comparator。没有自有检查进程等待收尾。

## 2026-12-15 15:48 UTC 接续记录

Lacia 本轮已按主端分派完成以下工作。旧交接中关于待证角势、双翼、平台的待办由本节覆盖。工作全在原单元，未提交，未动原格题面、上游输入或其他单元。

- `Lattice/Loop/ForcePhysical.lean` 的 `UniqueCFT.Selection.Loop.plane_filletData ν` 对每个 CriticalState 给出角宽 1/16 的 ForceControl、Shoulder.Balance 和 FilletVariation。用真实竖直扫动积分、平台费抵消、双端旋转与半面尾控制，结合 variation、full、euclidean、sweep、ward、hankel、ssa、ding 等组定理。FarArmBound、Calibrated 及参数由其他组合流，主端已整合真实角轨道。
- `Lattice/Report/Null` 分支给实核 Lawful 和不可见读数的重抽与平移，快速局域空间 localized、gauge、完备性、Banach–Steinhaus 一致化。Resampling 实核与有限局部环的 `extended_lift`、`continuous_lift` 同时给真实升阶和连续性。`Model/Report/Null/LowerInvisible.lean` 证明任意系数投影下真实不可见子空间等于提升映射降阶的像，允许非满射。
- `Lattice/Report/Arc` 分支给内外盒后验塔、移位、换字母、完整条件词比和商空间守恒。Wide.remote 给内盒外试验的快速衰减且外盒损失幂次固定。`ExpRing` 有限环指数单射，`Wide/Trial` 的有限后验赔率与解析试算吻合，经 JetOrigin 的共用超滤子极限得真实原点换字母，JetCenter 把同一固定弧送到 CellLaw。JetFixed、Spatial/FixedArc 由限制固定点还原完整图表与原始后验。`Spatial/Stationary.lean` 保留初始仪器，给全轨立方对称及真实谱态任意匹配系数环的 PosteriorUnique，增益来自原格 reference_bounds 与 Mixed 极限。
- `Model/Report/Spatial/ArcInput,ArcFamily,ArcStationary,ArcTransport,ArcLower` 使 CubeChart 上漂移的有限环零点对应全能级标记、物理平稳均值、投影相容与导数。`Model/Report/Null/LevelTransfer` 接限制方向的三能级标记。
- `Analysis/Rigidity/Ward/Nearby` 接紧集上统一短距上盖，Profile/ContactTrace、ContactExpansion、Contact、ContactMark 通过已实证的球壳投影、不变性、反演偶性同时消除跳项和方向边界项的附加前件。`Profile/ActualContact` 与 `Spatial/ArcContact` 的 `L.arc_contact` 已接实际短距展开和各槽 Ward 接触项，交给 variation 组。

- `Analysis/Rigidity/Velocity/CircuitSplit.lean` 的 `Circuit.split P L h N` 给竖直投影闭合、支撑数 ≤N 的任意有限包分割，控制沿有序路径的移动费用。按最大空档递归，保留一束剩余净荷，必要时取同号水平荷的受控比例并入。与 full、coulomb、ssa 和 central 的文件合流，用于通维稀疏压缩。

### 文件清单

本轮相对 `output/UniqueCFT/` 新增、未合并且已逐文件严格增量检查的模块如下，另有 `draft/ExcursionQuery.lean`，草稿只供查接口，不是正式输出。所有正式检查使用 `output/./check UniqueCFT/...lean -DwarningAsError=true`，未跑整库、最终公理白名单或 Comparator。单文件通过不表示整条主定理已通过核验。

- `Selection/Potential{PrimitiveIntegral,Box}.lean`
- `Lattice/Loop/Force{Box,BoxSample,BoxIntegral,Identity,Shape,Primitive,Growth,Physical}.lean`
- `Entropy/Loop/Fillet/{Arrival,Window,Column,Sandwich,Remote,Segment,ReferenceCost,Work,Charge,Positive,Opening,Equation}.lean`
- `Entropy/Loop/Turn/{Graph,Range,Base,Boundary,Order,Clock,Price,Reading,Gain}.lean`
- `Entropy/Loop/TurnGraph.lean`、`Entropy/Loop/TurnGraphLift.lean`
- `Lattice/Report/Null/{Region,Conditional,Separate,Law,Test,Reverse,Invisible,Transfer,FixedMean,Criterion,Actual,Shift,Stationary,Lift,Coefficient,Layer,Rapid,TensorRapid,Series,Leading,Ascent,Localized,PowerTail,LocalRapid,Complete,Gauge,Translate,Metric,Baire,RapidMap,Rows,Transport,Preserve}.lean`
- `Lattice/Report/Null/Resampling/{Variation,Action,Output,Scalar,Tensor,Operator,Leading,Physical,Real,RealTower,Nested,Result,Uniform}.lean`
- `Lattice/Report/Arc/{OddPanel,PairExchange,Tower,Exterior,ShiftPanel,ShiftTower,Erase,EraseIdentity,CoordinateLimit,WordRatio,WordChange,WordLaw,SingleChange,CellLaw,ClosedTransfer,CenterLaw,WideTower,ExpSeries,ExpRing,ExpEvaluation,ExpLimit,OriginLaw}.lean`
- `Lattice/Report/Arc/Wide/{Decay,Swap,Mean,Local,Drift,Gap,Remote,Trial}.lean`
- `Model/Report/Jet{Origin,Projection,Center,Fixed}.lean`
- `Model/Report/Spatial/{Trajectory,FixedArc,Posterior,Stationary,ArcInput,ArcFamily,ArcStationary,ArcTransport,ArcLower,ArcContact}.lean`
- `Model/Report/Null/{LevelTransfer,LowerInvisible}.lean`
- `Analysis/Rigidity/Ward/{Nearby,NearbyBound}.lean`
- `Model/Report/Profile/{ScalarShell,ContactTrace,ContactExpansion,Contact,ContactMark,ActualContact}.lean`
- `Analysis/Rigidity/Velocity/Circuit{Sign,Reserve,Packed,Recenter,Charge,Join,Tree,Split}.lean`

本轮 141 个正式源文件全部保留，复核各自 .olean 时间均不早于源码，未发现本人文件仍有检查进程。旧端的未合并路径仍照前节保留。未另改上游或纸面推导。

### 后续

本组已将入口交给主端和相邻组。通维稀疏压缩本身给出总收费界，未由此证明任意小尺度反向输运的对数损失界。主端当前改从 Grove、Project 与 Tariff 衔接有限维。若需复用旧支，可审查 ward 组的 CircuitProjectionPrice 和实际 packetLoss，不能把这个分支当作无条件 AnalyticMotion。本组未对原题作最终判定，后续合并和整体增量复核、公理与 Comparator 由主端统筹。

