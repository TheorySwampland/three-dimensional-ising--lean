# Lean 形式化

## 任务

### 形式化目标

在 [research-atlas-comparator 固定版](https://github.com/ACACIA0047/research-atlas-comparator/tree/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b) 的原定义下证明 [89 Main](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0089IsingSubsequentialQftExistence/Challenge.lean) 和 [13 VarianceNonGaussian](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0013ThreeDimensionalIsingLimit/VarianceNonGaussian/Challenge.lean)。两者都要求同一严格递减网格列上的固定高斯探针归一化和非零 OS 极限。后者再要求某个实 Schwartz 边缘非高斯。13 主问题、全网格唯一性、幂律归一化和共形协变超出本单元范围。

### 已有材料

复用 [A、B 源码](../nonzero-qft/output/)，先读[输入与版本](input/README.md)和[当前状态](work/STATE.md)。入口定理为 `CriticalState.exists_fourthTangent`。证明以 [Lake 工程](output/lakefile.toml) 中锁定的依赖为准。

### 资源和权限

* 写入限于本单元。其余仓库只读，复用相同版本的共享 mathlib 缓存与 A、B 编译产物的独立副本。
* 本机与其他任务共享 24 GB 内存，设置 `LEAN_NUM_THREADS=1` 增量构建。仅分批提交本单元，不推送。

## 证明推进

在原始定义之间证明转换引理。保留对所有正网格的要求和两种不同的探针，不引入额外公理或待证假设，不导入任何含未完成题目的 Challenge 模块。推进时更新[状态](work/STATE.md)，有复用价值的未完成文件存入 `draft/`。

## 交付

在 `output/` 交付可构建的源码、依赖、复现说明及题面映射。写明完整 Lean 类型、参数、假设和公理依赖。分别用 Comparator 对照两份原题。由 Owner 审核题意，Lean 检查证明。
