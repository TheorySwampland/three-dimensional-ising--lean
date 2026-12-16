# Orbit 交接

2026-12-15 11:59 UTC。以下均为已通过分模块增量检查的声明。合并、全库核验与 Comparator 由协调会话处理。

## 实际格点与伸缩

* [Limit/Orbit](../../output/UniqueCFT/Limit/Orbit.lean) 的 `transport_limit`、`transport_fixed`、`transport_fixed_compact` 处理格距倍率变动、同一律的伸缩固定点与紧倍率。依赖 [Limit/Transport](../../output/UniqueCFT/Limit/Transport.lean) 的可变测试输运。
* [Lattice/BubbleFinal](../../output/UniqueCFT/Lattice/BubbleFinal.lean) 给 `TwoPoint.radial_strict_anti`、`axial_sliding_power`、`root_sliding_power`。其中两个严格滑动幂只需原格临界态，径向严格性需要实际子列极限及其分离核。纯二进制估计在 `Analysis/Dyadic*`，格点输入在 `Lattice/Bubble*`。
* [Geometry/Cone/Diamond](../../output/UniqueCFT/Geometry/Cone/Diamond.lean) 的 `AxisHeights.centered` 与 `intercept` 从两端正高度、帽平均和穷尽前件给菱形读数。圆周 Tonelli 换角、反正弦测度、Abel 反演和割线刚性分在同目录及 `Analysis/Abel`、`Analysis/Secant`。尚须给出具体物理输入。
* [Conformal/Tube/Euclidean](../../output/UniqueCFT/Conformal/Tube/Euclidean.lean) 的 `RealTimeWard.time_ward_identity`、`conformal` 通过全管分布边值唯一性把实时间 Ward 传回欧氏核，保留实时间恒等式前件。

## 模作用

* [Conformal/Modular/Tomita](../../output/UniqueCFT/Conformal/Modular/Tomita.lean) 从代数和交换子对同一向量的循环性给模自同构、模共轭、谱截断、两侧尾界。一般实子空间、连续函数演算、解析核与光滑代数核在 `Analysis/Modular`。任意真空的支撑压缩见 [Conformal/FiniteChain/Support](../../output/UniqueCFT/Conformal/FiniteChain/Support.lean) 与 `CornerScore`。交换子的放大行列变换见 `Entropy/Purification/Complement`。
* [Conformal/Modular/Borchers](../../output/UniqueCFT/Conformal/Modular/Borchers.lean) 与 [Inclusion](../../output/UniqueCFT/Conformal/Modular/Inclusion/) 使用半侧包含和解析带，构造真实平移群、反射、模缩放与正能量上半平面延拓。`Analysis/Modular/Borchers`、`Analysis/Modular/Inclusion` 提供通用版本。
* [Conformal/Modular/Bisognano/Ground](../../output/UniqueCFT/Conformal/Modular/Bisognano/Ground.lean) 与 [Kinematics](../../output/UniqueCFT/Conformal/Modular/Bisognano/Kinematics.lean) 从实际子列极限 `hμ` 与同场 Wightman 重构 `hR` 给普通楔的真空模群、反射、对偶、Weyl 和全部运动学。证明以有序楔词的强全纯 Fourier 延拓为核心。普通磁场网 `ground` 和补全后的 `completedGround` 有相同普通楔。直接用旧网的 `cutData` 还需要 `GenericPlane`，后续应优先使用补全网。

## 平面与实时间局域性

[Model/PlaneLocality](../../output/UniqueCFT/Model/PlaneLocality.lean) 已消去平面相对局域性前件。给定 `hμ` 和 `hR`，直接使用 `GNS.plane_locality hμ hR`、`GNS.reconstructed_plane hμ hR`、`GNS.reconstructed_disk hμ hR D r`。最后一条接任意 `D : Records μ` 和任意实数半径。平面参数按 `Wick.planeSwap` 交换空间两轴，应用于零面几何时取 `physicalPlane`。

1. [Conformal/Transfer/Bilateral/Complex](../../output/UniqueCFT/Conformal/Transfer/Bilateral/Complex.lean) 的 `exists_bilateral_proxy ν` 选出同一局部算子的欧氏代表，对外部两端任意有界向量同时有效。格点双侧代理由 locality、ssa、coulomb 完成。
2. [Conformal/Modular/Locality](../../output/UniqueCFT/Conformal/Modular/Locality/) 的 `Sample`、`Reading`、`Order` 在原法向写出读数被插入前后的同一积分。`Turns`、`Displacement` 将两个组整体转到新法向，使用 direct_ising 的旋转几何与 reflection 的水平热延拓。
3. `Commute` 以半平面有界读数热像稠密、locality 的 `TimeCommute` 串接上述两个热次序，得到有界算子交换。variation 的 `PlaneCylinder` 和 direct_ising 的 `Separate` 去掉时空柱及其固定缓冲。

在 `output/` 运行 `./check UniqueCFT/Model/PlaneLocality.lean -DwarningAsError=true`，随后 `./check ../draft/OrbitAudit.lean -DwarningAsError=true`。上述平面三条、`kinematics` 和 `cutData` 的独立公理检查只列出 `propext`、`Classical.choice` 与 `Quot.sound`。

## 截锥与菱形

* [Conformal/Cap/Gap](../../output/UniqueCFT/Conformal/Cap/Gap.lean) 的 `Entropy.Sector.cap_gap K ξ` 完成 `20261211-ising-c4-02-entropy/cap.md` 的 (1)。任意楔运动学 K、任意向量 ξ 给一个共同非负荷，正反两向中只要指定平直楔与抛物剖面的模对数绝对一阶矩有限，该荷就等于长度乘读数差。对任意实竖直偏移 b 及正长度同时成立。`GapRatio` 给精确酉比值，`GapSlope` 从单侧参数微分得相同荷。显式引用可取 `capCharge`、`cap_charge_eq` 和 `reflected_cap_charge_eq`。
* [Conformal/Cap/Extension](../../output/UniqueCFT/Conformal/Cap/Extension.lean) 从普通楔及任一大截锥强模域传至任意截锥，完成 `20261214-fixed-point-subtraction/work/hair.md` 第三节的域延拓。gaussian 用 `regular_cut` 给 `Cap.admits_const_heated`，对每个正逆半径成立。`Antiunitary` 中 `Regular.antiunitary` 和 `Regular.antiunitary_value` 在固定真空的反酉对合下传递域及读数。
* [Conformal/Cap/Vertical](../../output/UniqueCFT/Conformal/Cap/Vertical.lean) 的 `Cap.vertical_region` 给全角竖直轮廓等于物理菱形。[Axis](../../output/UniqueCFT/Conformal/Cap/Axis.lean) 中 `shift_axis hμ hR hL hr hτ hA T ha`、`past_axis` 已将两个端点的模读数分别识别为同一热向量在下顶 T 与上顶 T 的 `lineReading`。保留 `0 ≤ L`、`2*ρ ≤ L`、`τ ∈ Ioc 0 1`、A 属于实际完成网的半径 ρ 中心菱形及长度大于 L。compact_orbit 接两端组合，locality 负责楔方位平均，scale 负责有限角及双盘衔接。

在 `output/` 运行 `./check ../draft/OrbitCapAudit.lean -DwarningAsError=true`。截锥差、反酉、共同域迁移、竖直区域、平移及反射读数已通过此检查，依赖公理仍仅上述三项。最终主命题及合并核验状态见 [STATE](../STATE.md)。

## 停写交接

2026-12-15 12:01 UTC。上述全部声明已逐文件通过增量检查。另有 [Conformal/Cap/Mean](../../output/UniqueCFT/Conformal/Cap/Mean.lean) 的 `mean_of_gap`、`mean_of_gap_neg` 与 `integrable_gap`，已用 `./check UniqueCFT/Conformal/Cap/Mean.lean -DwarningAsError=true` 核过，未加入审计草稿。无自有后台命令。最新独立审计为 `./check ../draft/OrbitCapAudit.lean -DwarningAsError=true`，七项均仅常规三公理。所有文件留在共享工作树，未提交。未合并部分含 `Conformal/Transfer/Bilateral/{Sesquilinear,Coordinate,Complex}`、`Conformal/Modular/Locality/{Sample,Reading,Order,Turns,Displacement,Commute}`、`Model/PlaneLocality`、`Conformal/Cap/{GapRatio,GapSlope,Gap,Antiunitary,Extension,Vertical,Axis,Mean}` 及以上早期各目录中我写的模块。跨组消费者已可直接导入。

下一条声明由 compact_orbit 汇合为 `UniqueCFT.Cap.endpoints`，从两端同一 q 与楔平均得到两侧 `CapSide`。尚待 scale 组合 `ProbeComparison` 及最终实际四角输入，合并前以各组实时状态为准。旧 `Conformal.Modular.Sector.Hair` 的额外二次剖面对偶前件据 geometry_gap 已由 `Conformal.Sector.{Outward,Fill,Laws}` 绕开，无需再接。无其余本分支未过的正式文件。请勿将以上模块进展与最终唯一 CFT 的 Comparator 核验混同。

## 续接实证

2026-12-15 12:38 UTC。新主端续接中，以下新增文件未提交，均在 output 下用 ./check 路径 -DwarningAsError=true 单独核验通过。没有整包或 Comparator 核验。此前停写指令仅指旧端。

* Geometry/Sector/Wing{Price,Height,Outer}.lean 证明有限速翼的上盖，旋转后作同一个趋零竖移，进入任意固定放大的截锥。Conformal/Modular/Sector/{Outer,WingLimit}.lean 将半径异常集压为可数并用真实翼内盖和开片传播给出 body_converges。已交 central 装配 DiskLaw。
* Analysis/Coupling/Involution.lean、Entropy/Planar/{Adapted,PullEvent}.lean 与 Conformal/Kelvin/{Record,Law,Window,Germ}.lean。全离极点紧支测试从删平面逼近和 Hermite 重建给定律几乎处处的原样本。依此实现 Kelvin.sample 保测对合。任意有可求长边界的平面区域都给事件级传递，含无界外侧。Model/Fractional.lean 将 central 的 Kelvin.net、scale 的 GNS.fractional_of_record_kelvin 合成 GNS.reconstructed_fractional hμ hR hs，无额外物理前提。已交 inversion。
* Conformal/Kelvin/Local.lean 在任意时空开片删除反演极点。Conformal/Radial/{Chart,Records,ReflectTest,ChartMirror,Markov}.lean 以横向极点的球面图表把单位球内外同时换作正负半空间，利用原极限平面 Markov 性及 Wick 反射固定性给 Radial.separation hμ hcf、Radial.fixed hμ hm h hx，均为完整实 L² 交。central 负责同一球面空间上的压缩半群与紧致性。当前继续处理任意球心、半径上的换框、投影和谱传递。

## 球面插入

2026-12-15 13:02 UTC。仍在续接。以下 Conformal/Radial 文件均已用 output/check 单文件严格核验，尚未提交和全库合并。核验不含 Comparator。

* Ball、Affine、BallMarkov、Functional、Transfer。任意球心与正半径的内外分离、条件投影、相似变换作用。小球条件投影不改读数时，偏心收缩用固定球心的半群计算。实际 LocalFunctional 由 reflection 负责。
* Profile、LineGeometry、Along、Average。对各低模态，插入读数除小球半径的 d 次幂与半径无关。四阶导数由偏心球面的正时伸缩控制。沿整格周期时，均匀格点和减体积项在算子范数界下至多为常数乘输入范数除 N。
* Packet、PacketPower、High、Low、Residual、Base、PacketProjection。有限插入表、平方根截断、低能体积系数、高能严格衰减、余项逐点极限与统一八阶多项式支配、实指数换元。局部插入归一并投到单位球面后，在所有充分大的格长给出原表。下一步合并 Sum、Expansion、PacketBlock、BlockSplit，及 Model/Report/Projection/Sphere 桥。Semigroup、Spectrum 由 central 完成，Regularity 和 Analysis/Quadrature 由 profiles 完成。

2026-12-15 13:12 UTC。Conformal/Radial/{Sum,Expansion,PacketBlock,BlockSplit,BlockShift}.lean 和 Analysis/Scaling/BlockTail.lean 已以 -DwarningAsError=true 逐文件增量检查。支配收敛消去平方根截断，有限指数展开按 b^(3-d) 给出同一组基。真实半开报告格胞可直接调用 LocalFunctional.split_of_block 或首步正规化后的 split_of_block_succ，前件仅实际局部泛函、共形场、紧更新、核上衰减、原始多步微分插入与加权可和。另给商上的幂恒等和几何尾。

Model/Report/Projection/{Contact,Sphere,Extension,Centered}.lean 已逐文件严过。球内读数的球面投影等于外域条件期望，保持本质有界。平移到原点后，通过固定均匀分布校正给出局部零和核扰动。已交 reflection 装配真实局部泛函。另为 excursion 提供 Lattice/Report/Null/Forward.lean，已严过有限实测表对偶；Pair.lean 的极限版正在复检。所有文件保留在原工作树，未作整库或 Comparator 核验。

## 报告律与求积

2026-12-15 14:02 UTC 续写。以下均在 output/UniqueCFT 下，已用 ./check 加 -DwarningAsError=true 逐文件核验，各组装配另行负责。未合并、未提交，未做总核验和 Comparator。

* Conformal/Radial/Weighted、Analysis/Scaling/BlockTail 与 Model/Report/Projection/Fine 对接真实细化伸缩和指数截断。Lattice/Report/Insertion/{Truncate,Layer,EvenLayer} 给 D.evenDerivative 层展开、每层有界、偶性、指数衰减，交 reflection。
* Lattice/Report/Lift/{Table,Pair} 和 Lattice/Report/Null/{Forward,Pair,Integral,Kernel,Lawful,FullReverse,FieldPair,FieldTransport} 给真实连续报告律、正支撑、有限外词配对、DLR、局部反向核的任意连续函数扩展与不可见性保持。hankel 使用 Lift/{PairInput,PairLimit,PairRatio,PairBridge,PairTower}，其稿均完好，避免改名冲突。Model/Report/Null/Word 的 word 消去反向词的物理积分前件，已交 sweep.Dilate。
* Lattice/Report/Null/{Decompose,Evaluation,Polynomial,BoundedPosterior} 和 Model/Report/Projection/{Rapid,RapidPair} 给快速局域函数切层、有限环逐点评价、原场有界密度投影至报告后各半范数仅多项式损失，及实物积分公式 Radial.predict_pair。已交 excursion、central、sweep、variation。
* Analysis/Quadrature/{Order,Cell,Pack,Curve,Unfold,Far,Product} 给任意 p 阶纯方向导数的紧支撑实 Banach 格点求积，常数 2187。Analysis/Rigidity/Profile/{Window,WindowBound,Integral,Cutoff,Exterior,CutoffBound,Truncate,WeightedIntegral,Grid,GridSum,PointRapid,WindowSum,WeightedSum,TailIntegral} 用 full 的分离核和网格反向逼近，给两移动截断下直接从 normalized C f n (extendGrid y z) 到连续积分的任意负幂误差，见 Scheme.truncate_sum。已交 full 与 variation。正接外端权消除、球面通量与尾和。真实簇碰撞及读出幂次仍需跨组输入。

## 积分与真空估计

2026-12-15 14:50 UTC 续写。以下均在 output/UniqueCFT 下，已 ./check 加 -DwarningAsError=true 逐文件增量核验，未提交、未合并、未运行 Comparator。核验仅本端范围。

* Analysis/Rigidity/Profile/{Outer,Remove,Normal,OuterFlux,ExteriorSum,TailSum,RemoveSum,OuterSum,WholeSum,Odd}。格和与连续积分的远端截断可在相应的超三次幂上界下去掉，超四次幂时连续端二次速度通量趋零。偶截断的径向梯度与偶核、偶速度相乘后积分为零。
* Analysis/Rigidity/Ward/{VectorField,Boundary,VelocityBound,Regulated,Partial,Clear,DriveAt,FluxSupport,IntegrandMotion,ClippedMotion,InsideDeriv,RemoteLimit,RegulatedLimit,RegulatedDiff,RegulatedContinuous,Trajectory}。给任意共形速度的局部积分曲线和紧支撑 Banach 分部积分，按所有初始坐标微分，分离区核的一阶导数足够。在仅值远端超四次幂和低阶 Ward 律下，regulated_deriv 为速度路径上的真实积分导数，即 drive 减各 annulusFlux。regulated_continuous、regulated_diff 给与原有限差分稿同号的环带差公式。已交 variation、ssa。
* Lattice/Report/Arc/Far/{Absolute,Susceptible,LatticeSum,Double,Vacuum,VacuumPower,VacuumDecay,Uniform,Window,MarkedVacuum,MarkedTwo,MarkedAbove}。双腿谱展开消去非标记插入的余项，Banach–Steinhaus 给绝对和的单一 gauge 上界和空间四次幂统一控制。Model/Report/Null/{VacuumEstimate,VacuumEnergy,DensityVacuum,VacuumZero,OuterResponse}，Model/Report/Spatial/ArcVacuum 从真实 LevelFamily、StationaryLaw 和平稳系数弧消去标记幂、反向核、高阶差分、低模消失等前件。CubeChart.arc_susceptible、arc_fourth 已交 sweep 等，outer_response 已交 twopoint，原 V 在格和去 ζ 的误差为 C*H^Q/(H*S)。正接任意非偶标记 e≥3 与 J 的 Beyond 3。

2026-12-15 14:59 UTC。Lattice/Report/Arc/Far/Fourth、OuterRadius，Model/Report/Null/HighDecay、PairFourth，Model/Report/Spatial/ArcOuter 均逐文件严过。F.high_decay 对任意能级至少三的全部末标记给 Beyond 3，对左端先减真空，利用能级零的实状态全为常数。PairFourth 在平均与原标记的差属于不可见理想时给二者 Fourth；依赖 ding 的 PairAverageSub 接成 PairDecay，随后由 central 装配 PairTail。OuterRadius 的 outer_site、outer_radius、outer_radius_eq 固定差分偏移后统一网格半径。ArcOuter 给实际弧多点核加入任意能级至少三时的可积尾部，中央组接实际 arc_exterior。

2026-12-15 15:03 UTC。Model/Report/Null/PairDecay、Model/Report/Spatial/ArcTail 已 ./check 加 -DwarningAsError=true 增量严过，未合并。F.pair_fourth、F.pairAverage_fourth 将实际标记的球面对称投影与不可见余项合并，central 的 PairTail 已据此给超四次衰减，L.arc_tail 接回实际弧。已告 variation、central 及主端。多点短距由 full、ssa、landing、excursion 分工，未重复。

## 解析运动

2026-12-15 15:50 UTC 续写。以下均在 output/UniqueCFT 下，未合并、未提交，已用 ./check 加 -DwarningAsError=true 逐文件增量严检。

* Analysis/Rigidity/Velocity/{LogRatio,LogAngles,LogBlend,RateCenter,RateNearest,LogAnchor,CenterStep,CenterPath,AnchorPath,BendCompare,AnchorBend}。由有限解析样本取得共同的对数斜率，逐个增加锚时按最近者转移。沿任意长路径凸混合传递未知场，切换代价只受当前边长控制。anchor_variation 给任意固定 N 中心的归一化压力必要条件。与 scale、compact_orbit、direct_ising、euclidean 接口均已核过。
* Analysis/Rigidity/Velocity/{Branch,LogReference,BranchReference,BranchEdge,BranchCost}。固定深度而允许任意分支，所有后代记住祖先选择的二点；Branch.variation 给任意分块的必要运输下界。
* Analysis/Rigidity/Velocity/{CircuitRadial,CircuitShare,CircuitRatio,CircuitExtract,CircuitWitness}。radial_cost 无条件从有限样本及实际稀疏分解证明径向费用 ≤ D 乘边能与缺陷之和。Extract.speed 将强速度降至任意顶点价下的单枚可支付包。compact_gain 给同一有限包的正收益、输运预算和顶点预算，FlowRatio.affordable 对任意短负功档与较长正功档的流量比有界时给可支付性。仍缺同时实现可支付的单包证人；此路线仅归约，切勿当作已证。CircuitShare 中辅助和式为 share_sum_le，避免与 CircuitBalance 的 share_sum 冲突。
* Analysis/Rigidity/Chain/{TariffStay,TariffImprove}。以 Decrease 结构为输入，首尾严格收费导数吸收 work 的两端，用同一小正时刻得到更高 profit。依赖 finite_mixing 的 TariffWorkSum、ssa 的 TariffExpense、ward 的 TariffRise。central 另有 TariffWork，不改名、不覆盖。已交 gaussian 的 TariffBound。此新路线用的是弱原函数，无需上一条的全强速度证人。后续按主端最新路线处理。
