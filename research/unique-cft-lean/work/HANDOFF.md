# 唯一 CFT 接力

## Owner 指定的重启检查点

2026-12-15 16:13 UTC，t1gx。**已暂停，先读 [RESTART](RESTART.md)**。Owner 最新指令允许在检查点停下，优先于下文的继续运行计划。31/31 子端均已结束。两项后台任务已在本单元停妥并回收。未启动下一棒，未重启机器，未清理或发布文件。

[原题同名无条件主声明](../output/UniqueCFT/Comparator/Unique.lean) 已严格增量编译和公理核验。剩余任务是重启后用现有 Lake 缓存复验含单处配对优化的源码，重做最后的公理核验并运行主题 Comparator。正式主题未送检，辅助题共形重放暂停报告 failure。旧内容按时间保留。

[停写源码](check/t1gx/stop.sha256) · [缓存状态](check/t1gx/stop-count.txt) · [主证明变更](check/t1gx/stop-delta.txt) · [未合并工作树](check/t1gx/stop-proof-git.txt) · [上游状态](check/t1gx/stop-comparator-git.txt) · [分工](TEAM.md) · [证明](PROOF.md)

## 本轮状态

2026-12-15 15:58 UTC。t1gx 已完成原题的无条件 Lean 证明、严格增量编译和公理审计，正在做 [冻结复验](STATE.md)。[主声明](../output/UniqueCFT/Comparator/Unique.lean) 和 [证明导览](PROOF.md) 是当前入口。Owner 最新指令允许接近完成时续用本号 Credits，勿中断长核验，不启动下一棒或重启机器。以下保留 t1gn 的历史交接，不用其中的旧缺口判断现状。

## t1gn 交接

2026-12-15 12:05 UTC，原端 t1gn，t1gp 是附着界面。Owner 明确要求在 codex3 周余 1% 交接。31 个子端均已结束，任务所属的编译和后台写入均已停止。未提交、未推送。由 Research Lead t13y 独立启动选定的 codex1。旧的等积分用完或剩约 5,000 再交接安排已取消。不要在本端另开主会话、另开账户监控或更换账户。应力和纯幂归一化是独立工作。不联系 t1f5。

## 恢复入口

1. 在 `/Users/Reiko/Project/Research` 先读根及所在仓库的 `AGENTS.md`。Lacia 称人类 Owner。工作目录是 `Lean/three-dimensional-ising--lean/research/unique-cft-lean/`。从 [ENTRY](../ENTRY.md)、[TEAM](TEAM.md)、[STATE](STATE.md) 和 [构建指引](../output/README.md) 恢复。31 个角色有对应的[接力页](handoff/)。Owner 已授权子代理和增量检查，主端主要负责分工和装配。
2. 目标为 [题面](../input/Challenge.lean) 第一条 `exists_unique_cft_limit`，指纹 `c13d69b43ca0a7cb`。从任意临界最近邻 Ising 自由态沿全部正实格距得到同一非高斯场的弱及全部混合矩极限、Wightman 重建、单位二点系数、全分离核共形协变、任意正单位下所有非零弱极限的唯一正倍数分类。实际目标见 [Model.Interface](../output/UniqueCFT/Model/Interface.lean)。**尚未得到无附加前提的主定理。**
3. 本单元及补证都是本机未合并的工作树输入。Lean 仓 HEAD 为 `ca9f20d`，Comparator HEAD 为 `81a2b07` 且有预存修改。与 t1g8 的题面协调已经完成。保留上游 Ising I、Comparator 和本工程的工作树与 `.lake`，单取 Git HEAD 不能恢复。不要清理并发单元。不得把 Challenge、Reference、题面占位、未证的纸面推导或自添公理导入证明。
4. 对照 [停写源清单](check/stop.sha256)、[证明源码与草稿的 Git 状态](check/stop-proof-git.txt)、[本次补证](check/stop-attempt-git.txt) 和 [Comparator 现状](check/stop-comparator-git.txt)。Comparator 清单含其他人的并发修改。补证在 `research-atlas-cache/problem/0013-three-dimensional-ising-limit/attempt/20261215-unique-cft`，有 [59 个 Markdown 文件摘要](check/stop-attempt.sha256)，包括 ATTEMPT 和 58 个工作页。较晚新增的记录未全列入 ATTEMPT 索引。
5. 停写时 [这两份源码](check/stop-needs-check.txt) 无当前编译对象。先修 `Geometry/Polygon/Symmetry.lean` 的 `arcReflection_normal` 最后一处 simp，参 [twopoint](handoff/twopoint.md)。`Conformal/Spectrum/RailParity.lean` 已修约第 117 行的警告，待复检，见 [profiles](handoff/profiles.md)。另有 `draft/ConformalGapSeam.lean` 待修限定名，尚未纳入正式库。Short 的平台深度、截面 edge 和 Direction.sum 重名已处理，原来的两份 Short.Rate 已区分为 `Short.LongStrip` 和 `Short.Rate`。重跑受影响的依赖。

## 开始核验

以下为下一会话的恢复命令。交接时没有启动新的全库构建。沿用已固定的 Lean 4.37.0-rc1。若本机路径变动，先按构建说明恢复依赖。

```sh
cd /Users/Reiko/Project/Research/Lean/three-dimensional-ising--lean/research/unique-cft-lean/output
shasum -a 256 -c -s ../work/check/stop.sha256
(cd ../../../../../constructive-qft--comparator && shasum -a 256 -c -s "$OLDPWD/../input/comparator.sha256")
./layer
./check UniqueCFT/Conformal/Spectrum/RailParity.lean -DwarningAsError=true
./check UniqueCFT/Geometry/Polygon/Symmetry.lean -DwarningAsError=true
./check UniqueCFT/Model/Shared.lean -DwarningAsError=true
./check UniqueCFT.lean -DwarningAsError=true
./check Verify.lean -DwarningAsError=true
```

[题面清单](../input/comparator.sha256)对应题面仓提交 `c6da02e`。题面仓已更新时，在该提交的独立检出中核对。

单文件命令使用有并发上限的 `./check`，不会重建所有依赖。新代码先看 `./layer --frontier` 和实际声明。中期用 `LEAN_NUM_THREADS=2 ./verify --snapshot --checked --label resume` 做独立冻结核验，最终写者全停时用 `./verify`。本机内存有限，避免与内核重放或其他全量 Lake 构建同时执行。联合环境要检查命名冲突和未更新的上游。组内命令只按各自覆盖范围理解。

## 下一条主线

1. **磁场和伸缩**。[Model.Magnetic](../output/UniqueCFT/Model/Magnetic.lean) 中 `fixed_of_diamond_heights` 和 `conformal_of_diamond_heights` 已对实际子列及同一重建场证明，只剩 `Magnetic.WindowHeights`。用 `Magnetic.windowHeights_of_all` 取每个正 ρ 的 L = 2ρ。关键中间项为 [WholeScale](../output/UniqueCFT/Conformal/Magnetic/WholeScale.lean)、[HeatLeading](../output/UniqueCFT/Conformal/Magnetic/HeatLeading.lean)、[PlaneLocality](../output/UniqueCFT/Model/PlaneLocality.lean)。原始磁场网的圆盘等式未假设。用完成网 `completedGround`、`GNS.physicalPlane` 和 `Wick.orientedPlane`，后者交换平面坐标。实际平面与中心菱形已无需额外对易假设。
2. **从取等到高度**。先读 [Model.Shared](../output/UniqueCFT/Model/Shared.lean)。`GNS.physical_propagation` 已给传播，`h.shared hR hα ha hs` 在 `0 < α < 1/2` 下给两个平均相等、物理条带率的饱和与所有截锥的射线等式。hs 是 `GNS.TrialRows`。其上游 [Model.Cut](../output/UniqueCFT/Model/Cut.lean) 已由平衡切线获得 `cuts`、`disk_seams`，还要合流真实 `RailSchedule`、`RailMotion`、`Short.Budget`、`Stages`，重点是共同换框、`Deformation.rejoin` 和 `Budget.Comparison`。对照 reflection、profiles、direct_ising、finite_mixing、conformal_gap。
3. **截锥两端与四角**。在 [Heights](../output/UniqueCFT/Conformal/Sector/Transfer/Heights.lean) 用 `Entropy.Sector.PhysicalEnds.of_tube`，其传播与射线前件见上。仍须 compact_orbit 和 orbit 将正反截锥端值装成 `Cap.endpoints`，central 将实际独立臂装成 `Modular.Sector.DiskLaw`。scale 的下一声明 `Entropy.Sector.completed_heights` 后在 Model 层接 `fixed_of_diamond_heights`。详见 [scale](handoff/scale.md) 与 [central](handoff/central.md)。一枚固定切线给 CFT 存在，全部格距的唯一性另需下游。
4. **从角势到唯一性**。[Model.Reading](../output/UniqueCFT/Model/Reading.lean) 已给 `physical_strip ν p`。用 `Model.FiniteArm.Physical` 的 `UniformTables.of_completed`，补 `CompletedSteps`，结合角势、径向上下界、共同弧和 [环端值](../output/UniqueCFT/Model/Loop/Endpoint.lean) 推真实 `AngularInput`。尚需把潜势取等集与所用的平衡切线条件对齐，得到 `FixedOn`、`LocalRigidity`、端点比较。最后调 [AngularSelection.unique_cft](../output/UniqueCFT/Model/Conclusion.lean)。
5. **另一条全极限入口**。[Model.DualOrbit](../output/UniqueCFT/Model/DualOrbit.lean) 已给 `Report.DualOrbit.unique_cft`。两条任意大的不共振整数倍率的真实校准轨道已构造，仍须证明 `O.Settles`，即同一固定外表的有限修改下条件读数收敛。与 landing、classification、plane_entropy 对齐实际步进和能量界。任选一枚固定方差测试下全极限唯一即可调用 [Model.Uniqueness](../output/UniqueCFT/Model/Uniqueness.lean)，不再需要单列 Ward 条件。
6. **结题**。无条件主目标成立后再加题面同名适配、统一导入、公理审计与主定理 Comparator。只通过辅助命题或通过有条件引理都不能算主定理完成。

## 核验边界

见 [STATE](STATE.md)。仅两项辅助命题有 accepted。共形辅助命题的本机核验已完成构建、声明对比与公理检查，按停工要求中止尚在进行的独立内核重放，报告为 failure。保留原报告、日志与本机 `.lake/interrupted/conformal.export`。不宣称其通过，不将中止理解为数学反例。可待内存充足时在输出目录单独重跑 `LEAN_NUM_THREADS=2 lake --no-cache comparator --config comparator-conformal.json --inadvisably-no-sandbox --json`，另存新报告。该参数只用于可信本地 macOS 环境。

## 纸面入口

[原候选](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261214-absolute-magnetization/work/result.md) 对应 3a850841。另看 closure、landing、lift、diamond、ward，前一尝试 20261214-fixed-point-subtraction 的 turn、net、transfer、twodisk、restore，07 的 flow/fixed 与 drift/length。旧 DAG 在 `Topic/three-dimensional-ising/result/README.md`。Ising II 见 `research-release/manuscript/three-dimensional-ising/conformal-invariance/v3/en/paper.tex`。原 collar (1) 的一般不等式有反例，实际用法已有[割线修正](../output/UniqueCFT/Geometry/Collar.lean)。新补证见 [20261215-unique-cft](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261215-unique-cft/ATTEMPT.md)。
