# Repository Guide

三维 Ising 模型的 Lean 形式化。

## Boundary

内部调度留在私有工作区。公开 Lean 开发在 `TheorySwampland`，选定成果进入 `TheoryLandscape`。公开仓库不写入私有账号、会话信息或本机绝对路径。发布到 `TheoryLandscape` 须经 Owner 授权。

## Workflow

* 编写或修改任何文档，读 [Document Writing](metaflow/seed/document-writing.md)。

* 设计或演化任何流程，读 [Meta Workflow](metaflow/README.md)。

* 证明指定命题，读 [Lean Formalization](workflow/lean-formalization.md)。
* 新建 Lean 单元，读 [Lean Formalization Initialization](workflow/lean-formalization-initialization.md)。
* 维护仓库，读 [Repository Maintenance](AGENTS2.md)。

## Convention

* LaTeX
    * Prefer `latexmk` for its default configuration.

* Python
    * Use `uv` for dependencies and `uv run <command>` for execution.

* Lean
    * Manage toolchains with `elan`.
    * Share large local dependencies via `lake` overrides to save space.
