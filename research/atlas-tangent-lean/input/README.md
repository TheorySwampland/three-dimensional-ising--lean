# 输入与版本

* [Atlas 89 原文](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/problem/0089-ising-subsequential-qft-existence/source/entry.md)及 [Main](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0089IsingSubsequentialQftExistence/Challenge.lean)。
* [Atlas 13 的存在性附题原文](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/problem/0013-three-dimensional-ising-limit/source/13-ising-qft-existence-audit-2026-10-17.md)及 [VarianceNonGaussian](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0013ThreeDimensionalIsingLimit/VarianceNonGaussian/Challenge.lean)。[共用定义](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0013ThreeDimensionalIsingLimit/Definition.lean)规定了方差归一化极限和多项式条件。
* [A、B 的锁定源码](https://github.com/TheorySwampland/three-dimensional-ising--lean/tree/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output)与[两版题面依赖](../output/vendor/cqc/ORIGIN.md)。

两份题面原文、定义和 Challenge 均随 [Lake 清单](../output/lake-manifest.json) 固定的 Atlas Git 依赖取回。在恢复后的 `output/.lake/packages/research_atlas_comparator/` 中可按上述链接的仓库相对路径直接阅读。两个原始定理只用于核验。

## 本地原件

[Atlas 快照](atlas/)按 `72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b` 保存两题的原文、题意说明、当时的复核和状态、两份原始 Challenge、共用 Definition、Lake 配置与版本锁。[对象表](atlas.tree)列出上述 17 个文件现存副本的 blob。三份 Lean 源码、`lean-toolchain` 和两份 `review.toml` 与该提交的 `git ls-tree -r` 输出相同，其余 11 份只把仓库名、地址和链接改为现址。题面中的 `sorry` 原封保存，只有 Comparator 在题面侧单独读取。解答工程位于 [output](../output/)，其中没有导入 Challenge。快照的 `status.toml` 反映题面登记时的状态，本次核验在[本单元记录](../work/STATE.md)。

| 题目 | 题面原文 | 目标类型 | 解答 |
| --- | --- | --- | --- |
| #89 Main，Q-V | [Specified proposition](atlas/problem/0089-ising-subsequential-qft-existence/source/entry.md#specified-proposition) | [原声明](atlas/lean/ResearchAtlas/Atlas0089IsingSubsequentialQftExistence/Challenge.lean) | [Main](../output/AtlasTangent/Main.lean) |
| #13 VarianceNonGaussian，Q-V-NG | [Variance-normalized follow-up](atlas/problem/0013-three-dimensional-ising-limit/source/13-ising-qft-existence-audit-2026-10-17.md#variance-normalized-follow-up-from-the-shared-conversations) | [原声明](atlas/lean/ResearchAtlas/Atlas0013ThreeDimensionalIsingLimit/VarianceNonGaussian/Challenge.lean)和[共用定义](atlas/lean/ResearchAtlas/Atlas0013ThreeDimensionalIsingLimit/Definition.lean) | [VarianceNonGaussian](../output/AtlasTangent/VarianceNonGaussian.lean) |

## 版本与许可

新增的直接证明依赖是 [PositiveFourth.Common@90bf29f](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/90bf29fe63ea8bdc8c07896cf9082d7ee2d4be45/research/positive-fourth-lean/output/PositiveFourth/Common.lean)。[依赖清单](dependency.json)给出 14 个包版本的原仓、提交、子目录、目录树及许可文件摘要，含题面和 A、B 分别使用的两版 ConstructiveQFT。另列 Lean 工具链和七个已有移植的许可与声明。相同原件按 SHA-256 去重保存在 [license](license/) 中。`null` 表示该固定提交的仓库根目录未发现统一许可文件，不推定有公开分发权。

[上游核查](UPSTREAM.md)区分实际依赖和查重对照。[证明映射](../output/PROOF.md)标明与既有原稿和同仓双语稿对应的引理。可用 `uv run --no-project work/audit.py` 从单元根目录核对原件、声明及许可。
