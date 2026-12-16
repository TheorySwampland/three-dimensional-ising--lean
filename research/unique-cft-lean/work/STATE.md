# 核验状态

## 本轮停点

2026-12-15 16:13 UTC。Owner 允许停在检查点，所有本端作业已回收。[恢复入口](RESTART.md) 取代下文进行时的说明。原题无条件证明已完成首次增量与公理检查，**主题 Comparator 尚无判定**。

* 原快照的 Lake 日志有 417 个新增成功模块，停止时有 6,324 个 trace。这是缓存计数，不能视作已完成整图复验。恢复时以该快照为缓存基底，直接建优化版。见 [清单](check/t1gx/stop-count.txt)。
* 首轮审计后只有 [PathSpatial](../output/UniqueCFT/Conformal/Deformation/PathSpatial.lean) 作等价配对优化，和直接调用者均[单独增量通过](check/pair-incremental.log)。当前主图 8,224 文件、690,503 行，全库含根 8,963 文件、746,001 行。修改后全链公理检查待复核。旧快照、两版差异与导出仍在。
* [共形辅助题](check/t1gx/stop-judgement.txt) 的声明比较和公理项已成功，在本轮 Owner 指定停点中止默认内核，故独立报告为 failure。主题未送检。

主目标是 [`exists_unique_cft_limit`](../input/Challenge.lean)。[接口](../output/UniqueCFT/Model/Interface.lean)逐字使用题面右端。[原题同名声明](../output/UniqueCFT/Comparator/Unique.lean) 与 [模型定理](../output/UniqueCFT/Model/UniqueLimit.lean) 已在增量环境中证明。主入口只取一个临界态。纯幂归一化留给独立研究会话。

## 主题核验

2026-12-15 15:58 UTC，Lacia 在 t1gx。已向 t13y 报告原题闭合。Owner 后续指令允许在证明接近闭合后继续本号 Credits 至核验完成，保留长核验。

* [证明阅读说明](PROOF.md) 给出由真实端值、有限弧配对、任意维局部原函数及遗传刚性到全极限的调用链。主声明不依赖 `Chain.AnalyticMotion` 或能级维数上界。
* 15:51 UTC [原题增量编译](check/unique-incremental.log) 严格通过。[公理打印](check/unique-axioms.log) 对两个主入口均仅列 `propext`、`Classical.choice`、`Quot.sound`。[联合审计](check/unique-verify.log) 共 21,466 个导入、8,383 个项目模块、66,814 条本地定理及 217 个指定入口，另查实际轨道运动。拒绝 Challenge 与 Reference 导入、本地新公理和额外公理依赖。[分层检查](check/unique-layer.log) 通过 8,962 个库内文件。
* [导入闭包清单](check/unique-source.sha256) 包含 8,224 个正式 Lean 文件和四个项目配置。闭包共 690,488 行，非空 584,642 行。整个本地库连根入口计 8,963 份、745,986 行，非空 631,976 行。两个口径均排除上游、草稿和快照副本。公理审计覆盖聚合导入对象，范围与源码行数的两种统计各不相同。
* [原输入和工作树摘要](check/unique-working-verified.txt) 一致。[冻结](check/unique-freeze.log) 复用端值快照，5,895 个共同源码完全一致，当前正在 [Lake 复验](check/unique-build.log)。[主题配置](../output/comparator-unique.json) 仅核对原题首个声明，正式 Comparator 尚未判定。此前两个辅助题的 accepted 和共形单题的在跑内核重放均不作主题结论。
* [端值快照](check/endpoint-source.sha256) 的独立 Lake 构建已完成 33,897 项，见 [日志](check/endpoint-build.log) 和 [源摘要复验](check/endpoint-source-verified.txt)。历史阶段记录按时间倒序保留。

## 先前归约

[现行归约](../output/UniqueCFT/Model/Uniqueness.lean) 已给多条等价刻画。只需一枚固定测试下所有方差归一化子列极限相等，或某组单位下有一个非零全弱极限，或二、三进全列各自收敛。均无单列的 Ward 假设。由 [Model.Conclusion](../output/UniqueCFT/Model/Conclusion.lean) 还知一枚切线在二、三倍下固定就给同一非高斯 CFT 的存在。

## 真实端值与有限弧

2026-12-15 14:57 UTC。[实格端值](../output/UniqueCFT/Model/AngularEndpoint.lean) 对任意临界态与方差测试已给同一角表的取等固定性与端值差，不再假设窗口转移。取等态的 [共同立方图](../output/UniqueCFT/Model/Report/Spatial/Neighborhood.lean)、[强解析性](../output/UniqueCFT/Model/Report/PolymerActual.lean)、[三级中心单射](../output/UniqueCFT/Model/Report/LinearCenter.lean) 已直接闭合。[合流](../output/UniqueCFT/Model/PlaneRigidity.lean) 仍需下列数学输入，不能作为无条件主定理。

* [逐弧平衡](../output/UniqueCFT/Model/Report/Spatial/ArcBalance.lean) 要验证实际二点配对与有限环三级变换的自伴关系。其余在 [ArcPairing](../output/UniqueCFT/Model/Report/Spatial/ArcPairing.lean) 接到相对反对称差的步骤含同一个后验、真空泛函、基点、形式弧测试及 [Artin 逼近](../output/UniqueCFT/Analysis/Rigidity/Approx/Artin.lean)。[工作说明](APPROX.md) 给出算法。
* 任意维 [梯度不等式](../output/UniqueCFT/Analysis/Rigidity/Gradient/Descent.lean)、[曲线选择](../output/UniqueCFT/Analysis/Rigidity/Curve/Existence.lean) 与 [余维二解消](../output/UniqueCFT/Analysis/Rigidity/Newton/Rank.lean) 已分文件严过。零点附近任意长有限链的统一同步收缩仍缺。固定顶点数的速度界不能直接给链长一致的常数。
* [端值审计](check/resume-endpoint.log) 检查 6,733 个本地模块、56,619 个本地定理和 168 个指定入口。[有限弧聚合审计](check/resume-arc.log) 检查 7,692 个本地模块、20,775 个总导入、63,050 个本地定理和 188 个指定入口，以及真实轨道运动。只用 propext、Classical.choice、Quot.sound，不含 Challenge 或 Reference。这些是已导入的增量对象审计，不覆盖全部在写源码。
* [存在性快照](check/existence-source.sha256) 的 4,269 个本地模块导入闭包已完成 [Lake 构建](check/existence-build.log)，构建后摘要复核通过。正在其基础上增量构建 [端值快照](check/endpoint-source.sha256)，覆盖 5,896 个本地模块。共形单题的 [正式判定](check/resume-conformal.json) 仍未返回。存在性两题及主定理均没有正式判定。

## 端值与线性谱

2026-12-15 14:06 UTC。无条件主目标仍待完成。[本轮聚合审计](check/resume-contact.log) 载入 6,580 个项目模块、19,663 个总导入，核验 55,408 个本地定理声明、159 个指定入口和真实轨道运动。只允许 propext、Classical.choice、Quot.sound，导入图排除 Challenge 和 Reference。使用已有增量对象，以下新增模块中的 Join.Physical、Splice.Warp 和 AngularEndpoint 尚未纳入这次联合审计。

* [接触](../output/UniqueCFT/Model/Loop/ContactLimit.lean) 与 [滚动](../output/UniqueCFT/Model/Loop/PhysicalRoll.lean) 已在同一固定切线上闭合。上端接点的 [紧翼比较](../output/UniqueCFT/Model/Loop/Splice/Estimate.lean) 已从实格推出。[下端换元](../output/UniqueCFT/Geometry/Repair/Map.lean)、[积分](../output/UniqueCFT/Entropy/Repair/Warp/Amount.lean)、[计价](../output/UniqueCFT/Selection/Loop/Repair/Price.lean)、[下盖](../output/UniqueCFT/Model/Loop/Repair/Warp.lean) 及 [真实双列装配](../output/UniqueCFT/Model/AngularEndpoint.lean) 通过各自增量检查。仍需反凹窗口族 InwardFamily。
* [实际稳定邻域](../output/UniqueCFT/Model/Report/Split.lean) 给共同图、仪器的 [唯一固定核](../output/UniqueCFT/Lattice/Report/Lift/Invariant.lean)、固定态上的严格微分和三支线性谱。有限维中心的非线性漂移尚须解析图、标记互易性、局部长度界。高维中心不能直接套用秩至多二的结论。
* 冻结存在性构建及共形辅助题官方重放仍在进行，均未报正式判定。原题未提交 Comparator。

## 实格接通

2026-12-15 13:07 UTC。原题无条件唯一性仍待证。下列结论以当前源文件和增量对象为准。

* [共同试验行](../output/UniqueCFT/Model/TrialRows.lean) 已通过真实窄台、四角与截锥端点闭合。[存在性](../output/UniqueCFT/Model/Existence.lean) 给定任意临界态和方差测试，得到同一格距列上的非高斯共形量子场及严格维数界。两条[存在性辅助题](../output/UniqueCFT/Comparator/Existence.lean) 均已证明，[公理审计](check/existence-axioms.log) 覆盖 4,269 个本地模块和 36,770 个本地定理。冻结 [导入闭包](check/existence-source.sha256) 正在独立 Lake 构建，尚无这两题的正式 Comparator 判定。
* [角势选参](../output/UniqueCFT/Model/AngularPlane.lean) 从任意临界态构造所需参数。[肩部](../output/UniqueCFT/Lattice/Loop/ForcePhysical.lean)、[远臂](../output/UniqueCFT/Lattice/Inner/Far/Result.lean)、[校准](../output/UniqueCFT/Lattice/Loop/Anchor/Calibrated.lean) 与 [取等固定性](../output/UniqueCFT/Model/AngularFixed.lean) 均已接进 [总装](../output/UniqueCFT/Model/AngularLimit.lean)。尚需真实环端值转移及局部刚性。
* [线性分解](../output/UniqueCFT/Analysis/Scaling/Assemble.lean) 用观察到的有限个指数和一步紧性构造稳定、中心及不稳定投影。[仪器](../output/UniqueCFT/Analysis/Scaling/Instrument.lean) 从重抽的共同收缩给整个闭线性张成空间上的衰减。应用时仍需真实反向转移、投影、球面读数、低能展开与有限维中心控制。
* [聚合审计](check/resume-plane.log) 载入当时聚合入口的 5,201 个项目模块，18,284 个总导入，检查 44,418 个本地定理声明与 138 项指定定理以及真实轨道运动。仅用三项标准公理。此审计包括上述两条辅助题和角势选参，不含其余尚未导入的独立分支。共形辅助题的官方内核重放仍在进行。

## 接续核验

2026-12-15 12:40 UTC。原停写摘要和六份题面输入均匹配。RailParity、Polygon/Symmetry 与 Model/Shared 已严格复验。原题尚未闭合。共形辅助题已在独立快照中重新启动 Comparator，正式判定见单独报告，旧版中断记录未覆盖。

* [聚合增量审计](check/resume-union.log) 载入当时聚合入口的 4,831 个项目模块、17,914 个总导入，检查 41,458 个本地定理声明和 126 项指定定理以及真实轨道运动。只允许三项标准公理，没有导入 Challenge 或 Reference。此处使用现有增量编译对象，未覆盖其余分支或后续变更。
* [截锥两端](../output/UniqueCFT/Conformal/Cap/Probe.lean)、[四角](../output/UniqueCFT/Model/DiskLaw.lean)、[共同试验](../output/UniqueCFT/Model/TrialHeight.lean) 及 [平面分式作用](../output/UniqueCFT/Model/Fractional.lean) 已检查。共同试验行仍需真实的单平台比较。
* [正长割线](../output/UniqueCFT/Lattice/FiniteArm/Diagonal.lean) 以多边形损失上界的平方根量级选取正长度，给所有固定长度的共同预算。接 [删除](../output/UniqueCFT/Model/IsolatedSecant.lean) 后，角势导数趋零不再需要完整首斜率的原格收敛。[取等](../output/UniqueCFT/Model/AngularFixed.lean) 同时给固定性与饱和。仍须 [角势选参](../output/UniqueCFT/Model/AngularParameter.lean) 所用的远臂、水平力和变分，以及 [总装](../output/UniqueCFT/Model/AngularLimit.lean) 的试验、固定角带、局部刚性与环转移。

## 已有结论

以下按数学前提区分。新文件可能只做过独立的增量检查，联合验证范围见下方记录。

* [重建](../output/UniqueCFT/Model/Reconstruction.lean) 复用 Ising I 对任意非零弱极限的非高斯量子场重建。[分类](../output/UniqueCFT/Limit/Classification.lean) 证明全格距弱极限一旦存在且非零，就决定任意正单位下的全部非零子列极限与单位比值。
* [格距](../output/UniqueCFT/Limit/TwoMesh/Fixed.lean) 给出从完整二进列收敛及极限在三倍变换下固定到全格距收敛的证明。[标度](../output/UniqueCFT/Limit/Dilation.lean) 从全格距极限证明标准差比值与场律伸缩的共同指数。
* [临界轨道](../output/UniqueCFT/Model/OrbitReading.lean) 证明固定方差测试的全部极限律组成紧连通集。唯一性等价于每个正紧支测试的余弦读数聚值集无内点，也可改用偶矩。
* [二点函数](../output/UniqueCFT/Lattice/TwoPoint/Pointwise.lean) 对任一实际弱极限，证明远离碰撞点的局部一致收敛。[排除 Coulomb](../output/UniqueCFT/Lattice/HarmonicExclusion.lean) 从反射正性和四点缺陷得到矛盾。[滑动幂](../output/UniqueCFT/Lattice/BubbleFinal.lean) 结合平方泡界，给出无额外假设的严格界。[指数](../output/UniqueCFT/Model/Exponent.lean) 把任一方差比值指数限制在同一闭子区间内，该区间严格包含在 `(1/2, 3/4)` 中。指数的存在另需证明。
* [等价刻画](../output/UniqueCFT/Model/Reduction.lean) 将唯一 CFT 化为一枚固定测试下唯一性与一个伸缩协变实际极限的 Ward 恒等式。[局部版本](../output/UniqueCFT/Model/Local.lean) 只需每个高阶偶数阶的一个开片上时间方向的恒等式。[观测版本](../output/UniqueCFT/Model/Observation.lean) 将该条件化为有限观测表估计。三者均是有条件的归约。

* [真实原格平面态](../output/UniqueCFT/Lattice/PlanePure.lean) 的相容矩阵族为纯态。[圆盘](../output/UniqueCFT/Lattice/SweepIsing.lean) 的直扫、接触斜率与周长渐近已接入临界态。[格点环](../output/UniqueCFT/Lattice/Loop/Measured.lean) 给出真实圆帽首变分和单环预算。
* [磁窗耦合](../output/UniqueCFT/Field/Coupling/Magnetic.lean) 对任一实际弱极限和可数测试族可共同抽取并保留每个格点律。[矩核](../output/UniqueCFT/Lattice/Even/Moment.lean) 给出任意阶格点矩在有界窗中的强平方可积收敛。
* [平均选取](../output/UniqueCFT/Model/Balance.lean) 从任意临界态、固定方差测试和正平滑参数，选出同一弱子列极限及接触和条带平均的有序极限。每个这样的场都已得到非高斯重建。[接触包络](../output/UniqueCFT/Model/Contact.lean) 的加权上界不需要连续网假设。
* [共同比较](../output/UniqueCFT/Model/NetStrip.lean) 允许在上述格距上再抽一列。对真空网，若有矩形试探、平面刚体协变与几乎处处的圆盘比较，则两个平均相等，几乎所有半径的所有允许脉冲的端部损失趋于零。这些前件的实格部分已由 Model.WindowTrial 完成。
* [模自同构和共轭](../output/UniqueCFT/Conformal/Modular/Tomita.lean) 在代数和交换代数循环真空条件下成立。[有限观测](../output/UniqueCFT/Conformal/ObservationBoundReduction.lean) 对具有伸缩协变和分离核的实际切线已给出屏蔽估计。[单片合流](../output/UniqueCFT/Conformal/ObservationBoundPath.lean) 已从实格估计推出同一场的共形性。见[核验细节](OBSERVATION.md)。
* [单位真空](../output/UniqueCFT/Conformal/WordVacuum.lean) 已给出可分空间中任意单位向量的完整链式、纯化、恢复和模作用。[物理取等](../output/UniqueCFT/Model/Physical.lean) 给同一时空网上所有允许脉冲行的终端扩展实损失收敛至零，实际局部网与比较词已接入，剩余脉冲构造见 Model.Shared。
* [记录极限](../output/UniqueCFT/Lattice/Transfer/Bounded.lean) 已给任意实际弱极限上的共同抽取和有界闭片 germ 投影收敛。[局部读数](../output/UniqueCFT/Lattice/PlaneTrace/Germ.lean) 在任何开片均非平凡。[外库复用](UPSTREAM.md) 中的有限矩阵单位构造已接入平面网。

* [完成网](../output/UniqueCFT/Model/PlaneLocality.lean) 已证明任意实际子列及其重建场的平面与圆盘识别。[单窗](../output/UniqueCFT/Model/Isolated.lean) 和 [剖面](../output/UniqueCFT/Model/Cut.lean) 已在平衡切线上合流。[磁伸缩](../output/UniqueCFT/Model/Magnetic.lean) 已将同一实际场的固定性及共形性降至完成菱形高度。[共同脉冲](../output/UniqueCFT/Model/Shared.lean) 在实际试验行前提下给饱和与全部射线等式。
* [分块轨道](../output/UniqueCFT/Model/DualOrbit.lean) 已从两条真实轨道的条件读数收敛推出唯一 CFT，尚未证明读数收敛。其它剩余输入见 [HANDOFF](HANDOFF.md) 与 [TEAM](TEAM.md)。

## 2026-12-15 停写核验

* 正式 Lean 库含聚合入口共 4,791 文件、415,395 行，含注释和空行，非空 351,284 行。仅统计本单元。上游另有 105,810 行。所有未合并源码留在本机，[停写 SHA-256](check/stop.sha256) 包括库、验证入口和配置，摘要只标明保存状态。
* [独立冻结构建](check/milestone.log) 当时纳入 2,270 个模块中的 2,263 个，21,093 项本地定理声明与 62 个指定入口。[快照摘要](check/milestone.sha256) 在当时核对通过。后续增量不在该冻结结果内。
* [主入口增量审计](check/importaudit.log) 覆盖 4,113 模块、36,170 项定理声明、102 个指定入口。最后一次[扩展增量审计](check/objects.log) 从当时 4,738 个模块中取本地已编译且导入闭合的 4,732 个模块，17,815 个总导入，检查 40,933 个本地定理声明和 102 个指定入口。允许公理仅 propext、Classical.choice、Quot.sound，未导入 Challenge 或 Reference。此轮直接载入已有对象，未经过全量 Lake 依赖重建。定理数包含辅助声明。
* [扩展审计纳入文件](check/object-included.txt) 和 [当时排除的六个文件](check/object-excluded.txt) 与停写工作树有差异。停写时另有 [59 个未纳入文件](check/stop-after-audit.txt)，其中包括这六个，另有 [9 个已纳入路径在选取后变动](check/stop-changed-after-audit.txt)，均需下次复验。按编译对象时间戳还有 [2 项待检查](check/stop-needs-check.txt)。不得把现有编译对象当作全部源码已经核验。完整 Lake 复验、完整独立内核核验和主定理均未完成。
* [Comparator 组合报告](check/comparator.json) 为 accepted，包含 scaling_limit_has_dimension 和 spin_exponent_above_free。两份单项报告也均 accepted。[第三项](check/conformal.json) 为 failure，构建、导出、声明对比、公理检查均 success，默认 Lean 内核重放因 [本轮交接终止](check/conformal-interrupted.txt) 未完成。无内核报错文本。单项配置 comparator-conformal.json，三项配置 comparator-three.json 尚未送检。主目标未送检。macOS 的可信本地验证使用无沙箱参数。
* [原题六份输入](../input/comparator.sha256) 在交接时均匹配。未修改或提交上游工作树，未推送。本端已停止所有自有后台工作。原工程、未合并证明、草稿和缓存均保留。
