# 命题 B 的形式化状态

## 已证明

[NonGaussianQFT.Challenge](../output/NonGaussianQFT/Challenge.lean) 在题面提交 `3cb1ac6f220125060ea5463d13f57245c1469758` 的原命名空间下给出了两个同名声明。证明无额外假设，未改动 A 的 Lean 源码、题面或依赖锁文件。[声明与来源](../input/NONGAUSSIAN.md) · [证明说明](../output/NONGAUSSIAN.md)

| 题面登记名 | Lean 声明 | 核验配置 |
|---|---|---|
| NonGaussianQFT | `exists_non_gaussian_qft_limit` | [comparator-b.json](../output/comparator-b.json) |
| NonGaussianLimit | `Auxiliary.NonGaussianity.exists_nonGaussian_tangent` | [comparator-marginal.json](../output/comparator-marginal.json) |

共同入口 `CriticalState.exists_fourthTangent` 针对任一临界自由态，保留见证非高斯性的同一场律、严格递增整数半径序列、归一化探针的矩收敛和四个支撑两两分离的紧支撑测试函数。辅助声明通过 `FourthTangent.forall_probe` 更换探针而保留该序列。

## 实现

* [Thermodynamic](../output/NonGaussianQFT/Thermodynamic.lean) 和 [Current.Fourth](../output/NonGaussianQFT/Current/Fourth.lean) 一起消去了 [Reduction](../output/NonGaussianQFT/Reduction.lean) 中的第四累积量界条件。
* [Growth](../output/NonGaussianQFT/Growth.lean) 消去了 [Power](../output/NonGaussianQFT/Power.lean) 中的易感率条件。假定对所有 $0<δ<1$，$χ(r)^2/r^{3+δ}$ 都有界，便同时得到 [小代价修正](../output/NonGaussianQFT/Cutoff/Estimate.lean) 和 [正的修正代价下界](../output/NonGaussianQFT/Energy/Obstacle.lean)。[低记录](../output/NonGaussianQFT/Scale/Low.lean)将这两项结论置于同一尺度。
* [Detection](../output/NonGaussianQFT/Detection.lean) 把严格四阶亏损和分离四点见证接入 A 的 OS 极限。两个条件版本均作为独立的充分性定理保留，主声明不再取它们为输入。
* `NonGaussianQFT` 为独立 Lake 库，与 `NonzeroQFT` 共用构建缓存。修改底层模块时用 `lake build NonGaussianQFT.<模块>`，检查最终声明时用 `lake build NonGaussianQFT.Challenge`。从 [SETUP](../output/SETUP.md) 恢复依赖。

## 源码与依赖

以 `c12d68d` 为准，统计每个库的入口及同名目录下全部 Lean 文件，计入注释和空行。下表按源码所属目录去重，不把共享模块再次计入 B。

| 库 | 文件 | 行 |
|---|---:|---:|
| `NonzeroQFT` | 562 | 58,490 |
| `NonGaussianQFT` | 183 | 21,307 |
| 合计 | 745 | 79,797 |

B 的统计含四个 [DSS 移植模块](../output/vendor/openai-math/ORIGIN)的 903 行。表外的 `vendor/` 目录有 60 个 Lean 文件，共 32,591 行。两个库的行数均不计题面、mathlib 和传递依赖。B 复用 A 的紧性、矩收敛和 OS 重构，加入 B 前后的 Lake 依赖锁文件完全相同。更换机器只需 [output](../output/) 的受版本控制源码和 [SETUP](../output/SETUP.md) 所述依赖。

## 核验

2026-12-11，初次闭合提交 `5244de2` 完成全包构建，两项 Comparator 均返回 `accepted`。随后在 `c12d68d` 中将四阶不等式和反射证明统一到 [Grid.LimitBox](../output/NonGaussianQFT/Grid/LimitBox.lean) 的自由盒图与极限接口。增量构建重编了四个模块，定理类型与公理检查结果相同。对命题 A、B、辅助声明、共同极限和两条格点主估计运行 `#print axioms`，均只列出 `propext`、`Classical.choice`、`Quot.sound`。

本单元处理的 B 是子列命题。全极限唯一性、尺度协变和共形协变另属 C、D、E。本次工作保留原题的 Linux 沙箱与 macOS 无沙箱两种核验说明，实际运行平台为 macOS。

对最终源码 `c12d68d` 另取 Git 归档，在独立目录仅共享锁定的软件包依赖，从空构建目录运行 `lake build`，19,921 项完成。两项 Comparator 分别返回 `accepted`，题面比对、公理表和默认内核均成功。将 B 与辅助命题一起导出后，`lake check --from-export … --inadvisably-no-sandbox --paranoid --json` 亦返回 `accepted`，其中 Lean default、Lean paranoid、lean4lean、nanoda、con-leche、con-ron 均通过。导出闭包含 68,585 个定理、15,736 个定义、2 个不透明声明和上述 3 条公理，文件 SHA-256 为 `fc3520706af13877a6dc9c21bc30e8d63fa1239f69892649fb6a7dc7fa93a1dc`。
