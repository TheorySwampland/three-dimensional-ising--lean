# 三维临界 Ising 磁化场的唯一共形标度极限

[接力说明](work/HANDOFF.md) · [分工](work/TEAM.md) · [核验状态](work/STATE.md) · [观测分支](work/OBSERVATION.md) · [外库](work/UPSTREAM.md) · [构建](output/README.md)

## 任务

从零外场、单位最近邻耦合的立方格点临界自由态出发，证明 [`exists_unique_cft_limit`](../../../constructive-qft-comparator/QFTModel/Ising3D/QuantumFieldTheory/ScaleAndConformalCovariance/Challenge.lean)。固定[题面](input/Challenge.lean)的声明指纹为 `c13d69b43ca0a7cb`。沿全体正实格距依律及混合矩收敛，二点系数为一的同一极限场满足非高斯性、Wightman 重建和共形协变。任意正单位下的非零弱极限与该场只差唯一正常数。纯幂归一化为独立题目。

## 当前证明

[原题同名声明](output/UniqueCFT/Comparator/Unique.lean) 与 [模型定理](output/UniqueCFT/Model/UniqueLimit.lean) 已无条件接通，严格增量编译与联合公理审计通过。证明依赖见 [阅读说明](work/PROOF.md)，冻结源构建和正式 Comparator 分别以 [核验状态](work/STATE.md) 为准。

## 输入

* [Ising I](../ising-i-lean/ENTRY.md) 的 [Lean 工程](../ising-i-lean/output/README.md) 已提供一般正单位下非零弱极限的矩收敛、非高斯性和重建。本单元再证明唯一性与共形性。
* [全格距候选推导](../../../../research-atlas-cache/problem/0013-three-dimensional-ising-limit/attempt/20261214-absolute-magnetization/work/result.md) 对应 3a850841，前件尚待独立核验。[Ising II](../../../../research-release/manuscript/three-dimensional-ising/conformal-invariance/v3/en/paper.tex) 对应 319d07f4，保留其额外假设直至证明。
* [状态](work/STATE.md) 记载核验范围与剩余条件。[补题尝试](../../../../research-atlas-cache/problem/0013-three-dimensional-ising-limit/attempt/20261215-unique-cft/ATTEMPT.md) 用于补齐纸面论证。

## 构建与协作

* 正式实现放在 `output/UniqueCFT/`，草稿和独立探索放在 `draft/`、`work/`。使用 `namespace UniqueCFT`。公共定义从 `QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance.Definition` 导入，按需导入 Ising I 的证明。证明不导入题面，不添加公理或占位证明。未完成的输入明确作参数。
* 在 `output/` 使用 `./check UniqueCFT/Name.lean` 增量编译指定文件。它写入本单元独立的 olean 缓存并限制同时运行的检查数。合并时由协调会话统一运行 Lake 构建与公理检查。
* Owner 授权并行分工、在本单元写入和运行验证，必要时可在同一题目的指定尝试内补充数学论证。不改动上游工作树。与其它工作共用本机，按任务分文件。只有与题面同名同类型且通过 Comparator 的完整证明才可视为交付。
