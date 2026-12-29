# Lean Formalization

本单元处理 [constructive-qft--comparator 的三维 Ising 标度极限](https://github.com/ACACIA0047/constructive-qft--comparator/tree/3cb1ac6f220125060ea5463d13f57245c1469758/problem/ising-3d/scaling-limit)。Lean 工程固定题面提交 `3cb1ac6f220125060ea5463d13f57245c1469758`，使用相同的工具链、mathlib、定义和完整定理名。核验采用题面仓库的 [Verification](https://github.com/ACACIA0047/constructive-qft--comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/workflow/formalization.md#verification) 流程。

* [命题 A](output/NonzeroQFT/Challenge.lean)给出非零标量 OS 场子列。见[命题 A 的说明](output/README.md)和[状态](work/STATE.md)。
* [命题 B 和非高斯边缘分布](output/NonGaussianQFT/Challenge.lean)给出同一子列上的分离四阶累积量与任意归一化探针下的非高斯极限。见[证明说明](output/NONGAUSSIAN.md)和[状态](work/NONGAUSSIAN.md)。

两个库由同一个 Lake 工程管理。日常开发只构建当前修改的模块，核验具体命题时使用对应的 Comparator 配置。保留题面和 A 的独立入口。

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
