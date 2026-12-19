# Lean Formalization Initialization

为 Owner 指定的命题准备一个研究单元。遵守[仓库边界](../AGENTS.md#boundary)。

1. 对照指定版本的 Lean 题面和定义，记录声明全名、已证明的部分与本轮缺口。能复用现有单元时沿用其工程。
2. 新建单元时，把 [Lean 入口模板](../template/ENTRY.lean.zh.md) 复制为 `research/<unit>/ENTRY.md`。只填写本轮任务特有的内容，删去未用的选填项。正式 Lean 工程放在 `output/`。
3. 确认从仓根能定位题面、编辑范围和验收目标。委派时给出单元、目标声明和获准编辑的模块，执行步骤统一见 [Lean Formalization](lean-formalization.md)。
