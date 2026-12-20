# 接续状态

## Ising III

2026-12-20，云端原生 Lean 全量编译与验收通过。Linux x86-64 上使用 Lean 4.37.0-rc1，从空的项目输出目录逐模块编译，只复用第三方依赖缓存。10,194 个上游模块、3,671 个应力模块和两个验收入口共 13,867 项全部成功。

* [Verify.lean](../output/Verify.lean) 检查了 1,362 个应力模块中的 11,843 条可见局部定理。
* `VerifyIsingIII.lean` 核对了 44 个题面原型和 13 条总装及相关声明。57 条声明的来源全部匹配，所用公理仅有 `propext`、`Classical.choice`、`Quot.sound`。其中 `from_critical`、`exists_critical` 和 `from_limit` 均来自 [Assembly.Main](../output/StressTensor/IsingIII/Assembly/Main.lean)。

| 核验对象 | 提交或摘要 |
| --- | --- |
| [Ising 解答](https://github.com/TheorySwampland/three-dimensional-ising--lean/commit/198567091670602162341731e448cc351b0c6dcd) | `198567091670602162341731e448cc351b0c6dcd` |
| QFT 题面 | `85251e6248be39bb7dddbd483e4bde1b57261013` |
| OS 重构 | `9c49c441197100f95d42ac999db4299b0d28525e` |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| `VerifyIsingIII.lean`（SHA-256） | `84553a66e01ed9cea29568d4340d5790c03bf2e3308dd8190f91f4cb5f171669` |
| 云端回执原包（SHA-256） | `c24377f9503663a38239ed914ecd564b13f0bb8dda518761bae252a5afc8f794` |

## v2 阶段记录

2026-12-17，[v2](../input/README.md) 两条声明已按原名及原量词证明并编过。

| 声明 | 解答 | 指纹 |
| --- | --- | --- |
| `exists_stress_energy_tensor` | [Lattice](../output/StressTensor/Comparator/Lattice.lean) | `be72ea4259abe2bd` |
| `tendsto_lattice_stress_coefficient` | [Measurement](../output/StressTensor/Comparator/Measurement.lean) | `fc51a378dcb8e3b2` |

[联合报告](check/v2.json)的两项 `usesStatements` 均为空。[类型和公理审计](check/verify.log)从两个解答入口共加载 16723 个模块，其中本单元 1362 个。11843 条可见本单元定理声明的依赖均在 `propext`、`Classical.choice`、`Quot.sound` 之内。没有导入 Challenge、Reference 或分支审计文件。[输入核对](check/input.log)按压缩包对照 24 份 Lean 源与工具链。配套[证明导读](PROOF.md)逐步给出数学条件的来源。

### 复验记录

2026-12-17 UTC 在本单元运行 `./verify --all-local -j 3`，队列按实测内存限制同时活跃的 Lean 进程。依赖变更所及的模块已按拓扑顺序重编，最终 `../work/graph` 报 1525 个模块中待更新数为零。另行[加载全部分支](../draft/CheckLibrary.lean)复核了[12281 条可见定理声明](check/library.log)。这个计数包含编译器产生的辅助定理。正式解答采用上表所指的更小导入范围。

* [强版单独加载](check/lattice.json)、[测量单独加载](check/measurement.json)和[联合加载](check/v2.json)所得声明完全一致。扫描前缀为 `StressTensor`，三次均无未登记证明洞。
* [交叉核对](check/scope.log)显示强版到达 1356 个本单元模块，测量到达 9 个，两路共用 4 个，含联合入口共 1362 个。两路均未导入对方的原名声明。[核验程序](../output/Verify.lean)还在同一组存在性见证上应用公式 (C)，检查得到的极限确实为同一 $C$。
* [源码清单](check/source.sha256)覆盖正式解答实际用到的 1362 份 Lean 源文件，清单 SHA-256 为 `5fa4a1bc31bca0759416ba15a20149df4141619897f52a4a5280514e76fe0d43`。QFT 输入的 26 个已加载模块正好是 v2 去掉挑战模块的 23 个及另 3 个已核对的公共依赖。未加载独立唯一 CFT 声明。

## 两点系数

[原名原型声明](../output/StressTensor/Comparator/Measurement.lean)已严格编译。解答单独加载所得[声明指纹](check/measurement.json)为 `fc51a378dcb8e3b2`。独立[公理与导入审计](check/measurement.log)报告标准三项 `propext`、`Classical.choice`、`Quot.sound`，且未导入题面或参考解答。[复查程序](../draft/CheckMeasurement.lean)读取解答，配置见 [comparator-measurement.json](../output/comparator-measurement.json)。

1. [Magnetic](../output/StressTensor/Magnetic.lean) 与 [Axis](../output/StressTensor/Measurement/Axis.lean) 将方差单位下的磁二点结论换成给定 z，证明严格维数区间、轴向单位极限和对数比，不需纯幂振幅。
2. [Pair](../output/StressTensor/Measurement/Pair.lean) 与 [Triple](../output/StressTensor/Measurement/Triple.lean) 在相同的对角差上读取普通二、四自旋相关，分别得 $2C$ 和 $3\Delta/\pi$ 的归一化极限。
3. [Formula](../output/StressTensor/Measurement/Formula.lean) 在有限 n 消去定标和格距，再用磁极限和三点系数取极限，包含原题要求的最终正性和非零性。

## 强版实现

[原题证明](../output/StressTensor.lean)以任意一组原磁场见证为输入。[总装引理](../output/StressTensor/Construction/Main.lean)使用的两项网格估计均已从同一见证推出。

* [一般位移](../output/StressTensor/Ward/Response.lean)的 `Ward.displacement h` 先固定观测宽度取格距极限，再缩小物理宽度。使用原始加噪读数与任意重叠的磁窗，无需预设正的应力单位。
* [旋转比较](../output/StressTensor/Native/Rational/Limit/Main.lean)的 `mirrors h` 由[旋转窗同极限](../output/StressTensor/Local/RotatedWindow/Main.lean)和[双网格误差](../output/StressTensor/Affine/Rotated/Comparison.lean)推出。奇分母限制只用于中间网格，再以稠密性推广。

`draft/` 中的 CheckConstruction、CheckReduction 和 CheckGrid 以及各分支手记是阶段性记录。它们列出的条件在后续合并中逐步消去。正式结论以 [Comparator.lean](../output/StressTensor/Comparator.lean) 和 [Verify.lean](../output/Verify.lean) 为准。

### 已接通的推导

1. [归一化](../output/StressTensor/Probe/Main.lean)取任意磁方差单位。[双镜最低层](../output/StressTensor/Cone/Main.lean)由实际磁见证证明至多一维。[单窗提取](../output/StressTensor/Extraction/Main.lean)利用全张量低谱消失和谱隙，在整个外部磁记录的二次范数下取得点响应。
2. [真实网格](../output/StressTensor/Affine/Centered.lean)给共同的格距比较指数和固定比例极限。[中心移动](../output/StressTensor/Experiment/Transport.lean)及[相似变换](../output/StressTensor/Experiment/Similarity.lean)精确处理非格中心、任意实宽、两枚磁窗的物理单位和径向窗体积。内部卷积核取欧氏半径至多 1/16，以直接适配 1/8 内窗的比较范围。
3. [壳传递](../output/StressTensor/Construction/Shell.lean)由非零响应、简单性和磁对融合取得两种模板的变尺度强极限。磁槽与应力槽共用同一耦合。[两通道读数](../output/StressTensor/Construction/Observation.lean)与[固定定标](../output/StressTensor/Construction/Calibration.lean)先保留两单位的符号。
4. [重叠单次插入](../output/StressTensor/Contact/Main.lean)保留任意重叠磁窗，使用单近磁腿的奇性和磁荷消去。[固定实现](../output/StressTensor/Construction/Fixed.lean)在 Ward 归一化后由[真实模板及三点式](../output/StressTensor/Sign/Positive.lean)推出正号，再以[对角磁对](../output/StressTensor/Calibration.lean)的两个非零分量证明唯一。
5. [十四项性质](../output/StressTensor/Reduction.lean)对同一个插入成立，包括 TT 任意移动格点、分离核联合反射正和 Tσσ。所有前提及证明范围以相应 Lean 声明为准。

### 复查

从 [output](../output/README.md) 执行 `./verify -j 2`，复用本地共享对象，按依赖增量复验。该脚本不运行 Comparator。可单独运行 `../work/check-scope` 核对输入、源码清单、三份声明报告和配置，或用 `../work/graph StressTensor.Comparator --list` 查看待更新的解答依赖。日常协调见[分工](TEAM.md)，复用来源见[上游](UPSTREAM.md)。
