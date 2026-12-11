# Lean Formalization

本单元也承担同一题面下的命题 B 和辅助非高斯性命题。后续证明独立置于 `output/NonGaussianQFT/`，与 A 共享依赖和构建缓存。进度、剩余假设和核验见 [非高斯性](work/NONGAUSSIAN.md)。

在 Lean 中证明 [constructive-qft-comparator](https://github.com/ACACIA0047/constructive-qft-comparator/tree/3cb1ac6f220125060ea5463d13f57245c1469758) 中三维 Ising 标度极限的命题 A：[`ConstructiveQFT.Model.Ising3D.ScalingLimit.exists_nonzero_qft_limit`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Challenge.lean)。它断言临界磁化场沿某一网格子列收敛到非零的标量 OS 理论，数学陈述见 [A. Nonzero QFT](https://github.com/ACACIA0047/constructive-qft-comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/problem/ising-3d/scaling-limit/statement.md#a-nonzero-qft)。题面以提交 `3cb1ac6` 为准，不改动题面。工程使用与题面仓库相同的工具链与 mathlib，以该提交依赖题面仓库，并以相同的完整声明名给出证明；显式假设尚未全部消去时，主结果是以它们为假设的定理。核验方式见题面仓库 Formalization 流程的 [Verification](https://github.com/ACACIA0047/constructive-qft-comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/workflow/formalization.md#verification)。

输入见 [input/README.md](input/README.md)。

接续工作时，先阅读 [STATE.md](work/STATE.md)，了解哪些结论已经实现、哪些仍是待满足的条件。

## Resource and Permission

* 本机配置：Apple M2（8 核）、24 GB 内存、约 100 GB 可用硬盘，与其它研究会话共用；计算工具包括 Lean、Lake 与 Wolfram，不限于所列工具。
* 文件操作：允许读写本单元和临时目录；可以读取 `$HOME/Project/Research/` 下的其它仓库，并读取和复用 `$HOME/.local/share/lean/mathlib/v4.37.0-rc1`。
* 联网：允许。

## Development

以开发效率为先。日常专注于证明，按需对开发中的模块进行增量构建，复用已有的编译结果。额外检查仅在解决具体问题确有需要时进行，问题解决后即继续开发。

人类要求主动委派：只要能节省时间或提高质量，主会话与各级子代理都应把工作委派给新的子代理并行推进。大部分工作交给较便宜的 `gpt-6.2-sol`（推理档位 `xhigh`），困难部分交给 `gpt-6.2-astra`（推理档位 `xhigh`）。派生时显式指定模型与推理档位，并在任务说明中附上本段，使各级子代理遵循同一要求。

**开始大型实现前，先检索已有的形式化结果**，核对其实际声明和假设。AI 辅助的形式化发展迅速，许多新结果仅见于 GitHub 等处的新近仓库。

优先补齐证明中的关键缺口。已发表或公认的文献结果，以及可由 CAS 承担的大型计算，可以暂缓形式化：明确主证明所需的结论及其条件，写成注明出处的独立命题，作为目标定理的显式假设接入，留待其它任务消去。能以合理投入证明的结果仍予以证明；AI 生成的论证须在 Lean 中证明。

未完成的工作也应留有可接续的实物。Lean 草稿、辅助程序和必要数据保存在持久的 `draft/` 中，暂时无法构建的源码同样保留；有复用价值的补充证明和备选路线也可存放于此。缓存、临时日志和可再生成的输出不承担保存成果的职责，无需随每批工作反复备份。

推进中将新结果与剩余问题记入 [STATE.md](work/STATE.md)，完成情况与具体实现记录在状态与架构说明中。目标或工作方式变化时，相应修订控制文档，使下一会话读到一致、可用的指导。

## Delivery

人类负责确认最终定理的完整陈述是否忠实于原题，证明的正确性由 Lean 检查。交付时将陈述整理为便于阅读的形式，说明自定义概念的含义，列出显式假设及其出处，以及实际的公理依赖。

正式项目置于 `output/` 并通过构建，随附必要源码、修改过的第三方代码、工具链与依赖的版本及恢复说明，使其能够脱离研究目录独立使用。参考原文及所采用的版本保存在 `input/`。

## Heuristic

* 困难部分例如：开工时的证明蓝图、显式假设的陈述、多次尝试仍无进展的证明，以及形式化中暴露的数学缺口。
* 输入中的手稿与前序成果可直接作为出发点，无需投入大量资源复核。
* 证明受阻时，可以调整中间步骤与辅助陈述。
