# 核验状态

时间均为 UTC，净新增 Lean 行数含注释与空行，不计上游。账号为共享资源，不归算账号总消耗。

## 交付

已完成。每个临界自由态均一次选定严格递增正整数列和一个非零、中心化 OS 场律，在该律下每个非负非零实 Schwartz 测试都有严格负四阶累积量。另证四个非负紧支撑、闭支撑两两不交的测试在同律下联合四阶累积量严格为负。换任意归一化探针时复用原列，场律只经一个正倍数推前。没有额外未核验输入。

* [直接陈述](../output/PositiveFourth.lean) 与 [全探针陈述](../output/PositiveFourth/Common.lean) 位于 `ConstructiveQFT.Model.Ising3D.ScalingLimit`。证明提交 `90bf29f`，交付源码归档 `10e9b05`。见[中英文结论](../output/README.md)和[原稿映射](../output/PROOF.md)。
* [核验索引](verification/README.md) 收录版本、原题三项 Comparator 与新声明七项联合导出。三份比较报告和六内核回放均为 `accepted`。检查的传递公理为 `propext`、`Classical.choice`、`Quot.sound`。
* 本单元 15 个证明及投影模块共 1,090 行，两个独立 Lean 检查文件共 88 行。未把共享 A、B、库代码或其他会话消耗计入本单元。二幂选列、正下密度与全距离幂改进均不在交付范围。
* 从单元根目录运行 `uv run --no-project work/verification/audit.py` 可只读核对版本、文件散列、声明记录与核验结果，不调用 Lean。重建与回放见[说明](../output/SETUP.md)。

## 2026-12-12 02:17–02:22

初始化独立单元，核对评估、原稿和已核验 A、B。运行 `cd output && uv run --no-project share.py` 生成仅供本机使用的 Lake 覆盖。用 `./check-module --stdin` 对缓存做导入检查。已复核 `CriticalState.exists_fourthTangent_of_deficit` 的子列接口以及 `CriticalState.hasSupervolumeSusceptibility` 和 `CriticalState.hasFourthCumulantBound` 的传递公理，均只见标准三项。净新增 Lean 0 行。

下一步在选列上保留泡界，证明小窗亏损及四点单调性并接到同一场律。尚无新增主定理核验结论。

## 2026-12-12 02:23–02:28

[Selection](../output/PositiveFourth/Selection.lean) 在 B 的记录尺度上保留同列泡和界。[Window](../output/PositiveFourth/Window.lean) 从任意非负非零实 Schwartz 函数中取得直径至多一的小窗。窗口可远离原点，位移单射直接将每行放入 $Q_N$。[Bound](../output/PositiveFourth/Bound.lean) 给出加权格点估计。[Deficit](../output/PositiveFourth/Deficit.lean) 统一四点记号与题面分拆定义。[Limit](../output/PositiveFourth/Limit.lean) 在同一极限律上得到 $V(p)^4\le M(-\kappa_4(p))$，其中 $p$ 为非零小窗且 $V(p)>0$。

五个模块合计 355 行，经 `./check-module` 单线程增量编译。对选列、构窗、有限估计、极限估计和严格性运行 `#print axioms`，均为 `propext`、`Classical.choice`、`Quot.sound`。下一步从格点带标号的四点不等式与 Schwartz 的绝对求和证明逐项比较。

## 2026-12-12 02:28–02:31

[Spin](../output/PositiveFourth/Spin.lean) 用 A 的带标号单步 Wick 不等式证明临界自由态的四点符号，含重复格点。[Expansion](../output/PositiveFourth/Expansion.lean) 把三种配对和联合四点矩化为同指标集上的绝对收敛和。[Comparison](../output/PositiveFourth/Comparison.lean) 推出符号任意的四个测试在非负包络下的绝对值比较，再用小窗推出 `CriticalState.exists_strictFourth_tangent`。这是每个临界自由态下无额外输入的共同 OS 子列结论，严格性在选定同一场律后才量化测试。三模块增量编译通过，新增 220 行，累计 575 行。

已在导入端展开 `StrictFourth` 并查看主定理类型。对格点符号、绝对求和、极限比较和主定理的 `#print axioms` 均只见标准三项。继续整理换单位与非负分离见证、独立复现和最终核验。

## 2026-12-12 02:23–02:34

并行完成 [UnitOS](../output/PositiveFourth/UnitOS.lean)、[UnitMoment](../output/PositiveFourth/UnitMoment.lean) 和 [Unit](../output/PositiveFourth/Unit.lean) 的源码，编译串行。任一归一化探针的正方差给出唯一所用的振幅因子 $c=1/\sqrt{V(p)}$。已证弱收敛、各阶矩收敛、反射正性和 OS II 增长随该换单位传递。[Separation](../output/PositiveFourth/Separation.lean) 以 A 的光滑包络和四点比较加强 B 的见证，得到四个非负紧支撑测试，闭支撑两两不交且联合四阶累积量严格为负。

新增 316 行，累计 891 行。四模块均已编译。复核 `FourthTangent.changeUnit`、`HasOSMoments.smul`、`ProbeMomentsConverge.changeProbe_of_pos`、`connectedMoment_fieldLaw_smul`、`FourthTangent.negativeSeparatedFourth`，均只见标准三项公理。

## 2026-12-12 02:34–02:41

[Common](../output/PositiveFourth/Common.lean) 给出共同探针定理和指定边缘非高斯、同列尾部亏损、原题分拆累积量严格为负等推论。[主入口](../output/PositiveFourth.lean) 直接写出每个临界自由态下的量词和符号。[Projection](../output/PositiveFourth/Projection.lean) 独立提供题面三条原名推论。净新增 199 行，库与推论合计 15 个文件、1,090 行。[Verify](../output/Verify.lean) 另有 65 行类型与公理检查，未计入证明。

单线程 Lake 分批编译上述全部 15 个模块，最终默认构建成功，共 19,876 项，含依赖检查。旧工程和共享 mathlib 在构建时由 macOS 限制为只读，未重编。缓存的 vendor 模块重放旧警告，本次新增模块无警告。[构建摘要](verification/build.txt) 只保留新增构建和每步结论。[Lean 原始输出](verification/lean.txt) 来自 `lake env lean -j1 Verify.lean`，退出码 0。25 个传递公理检查均为同一标准三项，含移植的 DSS 协方差比较。已从锁定题面工具生成三份 Comparator 配置，分别核验原命题。增强命题另做内核回放。

## 2026-12-12 02:41–02:55

证明源码锁定于 `90bf29fe63ea8bdc8c07896cf9082d7ee2d4be45`。随后将检查文件中 `#check @PositiveFourthLimit.connected_neg` 改为 `#check PositiveFourthLimit.connected_neg`，消除打印名称的显示故障。重新检查的 25 个公理列表一致，原始输出已更新。另有 23 行独立环境检查 [Import](verification/Import.lean)。[实际导入](verification/import.txt)有本包 15、B 181、A 531 个模块，题面仓仅 4 个 Foundation 模块和 2 个 OS 模块。解答未加载任何 Challenge 或辅助占位题面。

已核对 12 个原稿文件与 Git 对象，按内容去重保存许可证。用 Git 归档提取 `10e9b05e0d2055c50a832fdab11590143ddf61ec` 的独立输出目录，25 项源码和配置的校验和匹配，11 个外部包可在新位置只读复用。当前 [B 的 Comparator](verification/comparator-b.json) 已通过，另两项与增强命题导出检查待记录。

## 2026-12-12 02:40–03:24

从 `output/` 在 macOS 上运行锁定 Lean 的 `lake comparator --config <配置> --inadvisably-no-sandbox --json`。三项均由原始题面和本单元的 `PositiveFourth.Projection` 分别构建并导出。没有向 Comparator 提供预制导出。完整报告保留题面独立构建产生的占位警告和依赖模块重放的旧警告。解答不含题面占位模块。

| 原题登记 | 配置 | 完整报告 | 题面、公理与默认内核 |
| --- | --- | --- | --- |
| NonzeroQFT | [A](../output/comparator-a.json) | [JSON](verification/comparator-a.json) | accepted |
| NonGaussianQFT | [B](../output/comparator-b.json) | [JSON](verification/comparator-b.json) | accepted |
| NonGaussianLimit | [边缘](../output/comparator-marginal.json) | [JSON](verification/comparator-marginal.json) | accepted |

上述结论针对原名推论。逐测试严格性的新增定理单独导出核验。题面提交为 `3cb1ac6f220125060ea5463d13f57245c1469758`。三次执行共用既有编译缓存，报告中的 `sandboxed` 均为 `false`。目录写保护独立于 Comparator 内建沙箱。协调端调整资源后，后续重核验逐命令使用 `research-task/.state/lock/lean.lock` 和 `LEAN_NUM_THREADS=1`。本阶段证明源码新增 0 行。

## 2026-12-12 03:24–03:32

从仓根对 `10e9b05e0d2055c50a832fdab11590143ddf61ec:research/positive-fourth-lean/output` 运行 `git archive`，输出树为 `4a4647ee3e49592c411b8560aef9786cf21c5266`。在新位置从空的本包构建目录开始，按 [SETUP](../output/SETUP.md) 以原基础包绝对路径运行 `share.py`。检查 `LEAN_PATH` 包含新位置而不含旧的本单元编译目录。重新构建的只有 15 个新增模块。旧 A、B、题面和共享 mathlib 由写保护下的既有缓存提供。未在空机器上重新编译这些外部依赖。

[恢复摘要](verification/recovery.txt)保留 25 个文件的散列检查结果和各步构建范围。最终 `lake build` 成功，`lake env lean -j1 Verify.lean` 退出码为 0，`cmp` 确认输出与 [lean.txt](verification/lean.txt) 逐字节相同。证明源码新增 0 行。后续增强声明的回放使用此次恢复项目。

## 2026-12-12 03:32–03:42

从恢复目录运行 [export-proof](../output/export-proof)，导出七条新声明的联合证明闭包，用于 `lake check --from-export`。导出 SHA-256 为 `344f0fcc99020f65479ecdc2c7dabff8407eda316cbdd23d513447699eedede4`，共 793,714,374 字节。[只读索引程序](verification/closure.py)对原始 NDJSON 重新计算了相同散列，并确认七个根声明与指定的六项底层输入确实作为定理出现在导出中，包括 OpenAI DSS 的本机移植。对应记录有 68,668 条定理、15,743 条定义、2 条 opaque 和 3 条标准公理。详见[索引](verification/closure.json)。此统计是对七个根的传递依赖去重后的记录数，不代表本项新增工作量。

导出件在本机 `output/.lake/recovery-10e9b05/.lake/positive-fourth.ndjson`，可按固定版本重新生成。独立回放按队列进行，最终判定另记。

## 2026-12-12 03:38–04:02

在恢复目录对已导出的七条新声明运行一次 `lake check --from-export .lake/positive-fourth.ndjson --paranoid --inadvisably-no-sandbox --json`。命令在 03:38 UTC 已经开始，依协调端随后指令自然完成。退出码 0，判定 [accepted](verification/check.json)。Lean default、Lean paranoid、lean4lean、nanoda、con-leche、con-ron 六项皆成功。公理核对仅见标准三项。日志的依赖解析与构建两项为 `skipped`，因为直接读取前一步的固定导出。见[导出散列与工具链标记](verification/export.txt)。

本机 macOS 使用无 bubblewrap 模式，基础包与共享 mathlib 目录另设写保护。Lean 命令一直设置 `LEAN_NUM_THREADS=1`，第三方检查器有各自的并发行为，报告中 con-leche 自报 8 个 worker。没有另启整套回放。本阶段证明源码新增 0 行，无未决的证明或构建阻塞。
