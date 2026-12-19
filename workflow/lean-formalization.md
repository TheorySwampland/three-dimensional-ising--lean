# Lean Formalization

## Scope

以指定的 Lean 题面和定义为准。对照已有声明的假设、量词和结论，复用匹配的结果，不改题。

用 `git status --short --branch` 核对工作区，明确负责的模块，避开重叠编辑。

## Search

* 按关键词查[声明索引](https://github.com/TheorySwampland/three-dimensional-ising--lean-index)，在仓根运行 `../../Data/three-dimensional-ising--lean-index/lean-find <关键词>...`。
* 查已知文件或调用示例用 `rg`。复用前在当前导入环境用 `#check @<声明全名>` 确认类型和隐含参数。

## Incremental Check

在 `research/<unit>/output/` 沿用固定工具链、共享缓存和检查队列。按依赖顺序重查变动模块和受影响的下游目标。

优先使用单元的增量检查脚本。没有专用脚本时，运行 `lake build +<目标模块>:olean`。

## Acceptance

* 确认检查覆盖目标声明，核对完整类型和依赖，排除 `sorry`、`admit` 和新增公理。
* 用 `#print axioms <声明全名>` 核查公理，只允许 `propext`、`Classical.choice`、`Quot.sound`。

## Commit

按可独立核查的阶段分批提交。核对 `git diff --cached`，只提交自己的文件或改动块。交付时列明最新提交、验证范围、未提交项和剩余目标。
