# Input

题面、证明来源与可复用的 Lean 资源。链接固定到提交，对应仓库在本机 `$HOME/Project/Research/` 下有克隆。

## Statement

* [Challenge.lean](https://github.com/ACACIA0047/constructive-qft-comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Challenge.lean)：命题 A `exists_nonzero_qft_limit`，以及同一题目的命题 B–E。
* [statement.md](https://github.com/ACACIA0047/constructive-qft-comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/problem/ising-3d/scaling-limit/statement.md#a-nonzero-qft)：命题 A 的数学陈述、阅读顺序与相对来源的偏差。

## Proof Source

* [evidence.md](https://github.com/ACACIA0047/constructive-qft-comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/problem/ising-3d/evidence.md)：命题 A 及各辅助命题对应的手稿论证与剩余证明义务。题面仓库的 [Auxiliary](https://github.com/ACACIA0047/constructive-qft-comparator/tree/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Auxiliary) 把 A 拆成收敛与重构两组辅助命题。
* [Atlas #89](https://github.com/ACACIA0047/research-atlas-cache/blob/24f1092a125a9e933aeaad91a675bada59158d70/problem/0089-ising-subsequential-qft-existence/problem.md)：命题的原始表述与证明链的来源表。
* [Independent written review](https://github.com/yuriever/theoretical-physics-research-atlas/blob/a722fedb9ed234a86b93970e30ffcc32a6a0c9f5/research/records/89-ising-qft-proof-review-2026-10-18.md)：对该证明链的书面复核，结论为通过。
* 手稿由 AI 研究会话写成，位于 [ising-model](https://github.com/ACACIA0047/ising-model) 仓库，本机克隆为 `$HOME/Project/Research/Topic/ising-model`。

## Lean

* 题面仓库的 [REPOSITORY.yaml](https://github.com/ACACIA0047/constructive-qft-comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/REPOSITORY.yaml)：已调研的 Lean 参考仓库。
* 题面仓库的 Lake 工程通过 package overrides 复用本机共享的 mathlib 构建 `$HOME/.local/share/lean/mathlib/v4.37.0-rc1`，见其 `lean/.lake/package-overrides.json`。
