# Repository Guide

Lean formalization of the three-dimensional Ising model.

## Boundary

Internal scheduling stays in the private workspace. Public Lean development is in `TheorySwampland`, and selected results go to `TheoryLandscape`. Public repositories contain no private accounts, session information or absolute local paths. Publishing to `TheoryLandscape` requires authorization from Owner.

## Workflow

* Writing or changing any document: [Document Writing](metaflow/seed/document-writing.md).

* Designing or evolving any workflow: [Meta Workflow](metaflow/README.md).

* Proving a given statement: [Lean Formalization](workflow/lean-formalization.md).
* Creating a Lean unit: [Lean Formalization Initialization](workflow/lean-formalization-initialization.md).
* Maintaining the repository: [Repository Maintenance](AGENTS2.md).

## Convention

* LaTeX
    * Prefer `latexmk` for its default configuration.

* Python
    * Use `uv` for dependencies and `uv run <command>` for execution.

* Lean
    * Manage toolchains with `elan`.
    * Share large local dependencies via `lake` overrides to save space.
