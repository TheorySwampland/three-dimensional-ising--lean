# Repository Maintenance

## Architecture

Repository instructions and workflows hold only conventions that stay stable across tasks. The goal and acceptance entry of a unit are in its `ENTRY.md`. The delegator gives the division of work, sources, permissions and budget with each task.

* `research/<unit>/`: a research unit, with its Lean project in `output/`.
* `sidecar/`: auxiliary material.
* `workflow/`: workflows.
* `template/`: unit templates.
* [Seed](metaflow/seed/README.md): distributed by RepositorySeed. Keep `metaflow/seed/` verbatim, and put repository-specific metaflow in `metaflow/`.

## Boundary

* Every maintenance task follows the [repository boundary](AGENTS.md#boundary).
