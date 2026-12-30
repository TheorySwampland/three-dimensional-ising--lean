# Repository Maintenance

## Architecture

仓库指令和流程只写跨任务稳定的约定。单元目标和验收入口写在单元的 `ENTRY.md`。单次任务的分工、资料范围、权限和预算由委派方随任务给出。

* `research/<unit>/` 是研究单元，Lean 工程在该单元的 `output/`。辅助材料放在 `sidecar/`。
* `workflow/` 放执行流程，`template/` 放单元模板。
* [Seed](metaflow/seed/README.md) 由 RepositorySeed 分发。保持 `metaflow/seed/` 原样，仓库特有的元流程放在 `metaflow/`。

## Meta

* 接受新需求，或调整架构、导航文档、流程、模板、脚本与配置，读 [Meta Workflow](metaflow/README.md)。
* 所有维护任务遵守[仓库边界](AGENTS.md#boundary)。
