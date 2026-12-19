# Lean Formalization Initialization

为指定命题准备研究单元，遵守[仓库边界](../AGENTS.md#boundary)。

1. 核对 Lean 题面、定义版本和目标声明全名。能复用现有单元时沿用其工程。
2. 新建单元时，把 [Lean 入口模板](../template/ENTRY.lean.zh.md) 复制为 `research/<unit>/ENTRY.md`，填写单元信息，删去未用的选填项。正式 Lean 工程放在 `output/`。
3. 确认从入口能定位题面、工程和验收目标。证明步骤见 [Lean Formalization](lean-formalization.md)。
