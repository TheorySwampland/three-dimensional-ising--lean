# Ising Lean 形式化

## 开工

* 只依据 Owner 确认的 Lean 题面、定义和本地证明。核对量词、假设和结论，复用已有结果，不改题。例如，固定模板中两个正定标的唯一性不能代替一般应力唯一性。
* 不读旧会话、记忆、交接或其他端讨论。禁止检索、阅读、下载或索取 Huang 的 Ising 论文、附录、源码、副本及相关对照。恢复或压缩上下文后继续遵守，获准启用子端时逐一传达。
* 运行 `git status --short --branch`，确认负责的模块，避开重叠编辑，保留他人改动。

## 检索

* 不知道定理名时，在仓根用 [lean-find](https://github.com/TheorySwampland/three-dimensional-ising--lean-index) 跨行查声明，如 `../../Data/three-dimensional-ising--lean-index/lean-find ward smeared calibration`。索引含未提交改动，并发刷新时可能读到上一版。
* 已知文件、查调用或找证明写法时用 `rg`。在实际导入环境中用 `#check @声明全名` 确认类型和隐含参数。

## 增量检查

* 在 `research/<unit>/output/` 沿用固定工具链、共享缓存和检查队列。按依赖顺序重查改动及受影响的下游目标。无专用脚本时用 `lake build +<模块名>:olean`，避免清缓存和全库重编。
* 在应力单元中，依赖已就绪时用 `./check StressTensor/Ward/Balance.lean`。依赖有变时用 `../work/graph StressTensor.Ward.Balance --check -j 1`。将示例替换为本轮目标模块。
* 对照原题核验实际导出声明及依赖。用 `#print axioms 声明全名` 核查公理，仅允许 `propext`、`Classical.choice`、`Quot.sound`。确认无 `sorry`、`admit` 和新增公理。
* 应力单元现有 `./verify` 的目标只有 v2 两项。保留历史模块名，不运行 Comparator、双导出或独立重放。

## 提交

* 每完成一个可独立核查的阶段就提交。核对 `git diff --cached`，只提交自己的文件或改动块。交付时列出最新提交、验证范围、未提交项和剩余目标。
* 内部调度留在私有工作区。公开 Lean 开发在 `TheorySwampland`，选定成果进入 `TheoryLandscape`。公开仓库不得包含私有账号、会话信息或本机绝对路径。推送和发布须有 Owner 授权。
