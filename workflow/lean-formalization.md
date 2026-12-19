# Lean Formalization

## Scope

* 遵守[仓库边界](../AGENTS.md#boundary)。只依据 Owner 确认的 Lean 题面、定义和已有本地证明。核对量词、假设和结论，只补尚缺的证明，不改题。固定模板中两个正定标的唯一性不能代替一般应力唯一性。
* 运行 `git status --short --branch`，确认负责的模块，避开重叠编辑，保留他人改动。

## Search

* 不知道定理名时，在仓根用 [lean-find](https://github.com/TheorySwampland/three-dimensional-ising--lean-index) 跨行查声明。索引可能含未提交改动或仍在刷新的旧数据。
* 已知文件、查调用或找证明写法时用 `rg`。在实际导入环境中用 `#check @<声明全名>` 确认类型和隐含参数。

```sh
../../Data/three-dimensional-ising--lean-index/lean-find ward smeared calibration
```

## Incremental Check

在 `research/<unit>/output/` 沿用固定工具链、共享缓存和检查队列。按依赖顺序重查变动模块及受影响的下游目标，避免清缓存或全库重编。

| 场景 | 命令 |
| --- | --- |
| 应力单元，依赖已就绪 | `./check <相对文件路径>.lean` |
| 应力单元，依赖有变 | `../work/graph <目标模块> --check -j 1` |
| 单元没有专用脚本 | `lake build +<目标模块>:olean` |

## Acceptance

* 核对最终声明的完整类型、依赖和证明。用 `#print axioms <声明全名>` 检查公理，仅允许 `propext`、`Classical.choice`、`Quot.sound`。确认无 `sorry`、`admit` 和新增公理。
* 核实检查脚本是否覆盖当前命题。应力单元的 `./verify` 只针对 v2 两项目标。保留历史模块名，不运行 Comparator、双导出或独立重放。

## Commit

每完成一个可独立核查的阶段就提交。核对 `git diff --cached`，只提交自己的文件或改动块。交付时列出最新提交、验证范围、未提交项和剩余目标。
