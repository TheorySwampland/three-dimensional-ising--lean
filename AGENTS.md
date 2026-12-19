# Repository Guide

三维 Ising 模型的 Lean 形式化。

## Boundary

内部调度留在私有工作区。公开 Lean 开发在 `TheorySwampland`，选定成果进入 `TheoryLandscape`。公开仓库不写入私有账号、会话信息或本机绝对路径。推送和发布须经 Owner 授权。

## Task

* 证明指定命题，读 [Lean Formalization](workflow/lean-formalization.md)。
* 其他探索任务，从 `research/<unit>/ENTRY.md` 开始。探索任务及其子端不改本文件，不读 `AGENTS2.md`。
* 初始化单元或维护仓库，读 [Repository Maintenance](AGENTS2.md)。

## Convention

* Lean 用 `elan` 管理工具链，通过 Lake overrides 共享大型本地依赖。
* Python 用 `uv` 管理依赖，执行用 `uv run <command>`。
* LaTeX 优先用 `latexmk`，Wolfram 优先用 `WolframKernel -script <file.wl>`。
