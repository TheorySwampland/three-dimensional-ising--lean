# Lean Formalization

对三维临界零场最近邻铁磁 Ising 模型的每个自由态，在固定 `selectionProbe` 单位下一次选定严格递增的正整数半径列和一个非零 OS 极限场律。证明该律对每个非负非零实 Schwartz 测试的四阶累积量严格为负。保持同列弱收敛、全部混合矩收敛与 B 的分离四点见证。各测试的缺口可以不同。换归一化探针时只作正倍数缩放，保留该性质。

完整要求见[目标与原文范围](input/README.md)和[评估原段](input/review.md)。依赖[同仓 A、B 的锁定源码](https://github.com/TheorySwampland/three-dimensional-ising--lean/tree/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output)。新增目标没有标准 Comparator 题号。保留原题，核验 Lean 完整类型与传递公理，适用时另对照锁定的 Comparator。

[主声明](output/PositiveFourth.lean) 为 `ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.exists_strict_fourth_qft_limit`。[已证结论与量词](output/README.md) · [引理与原稿对照](output/PROOF.md) · [构建与核验](output/SETUP.md) · [上游核对](input/UPSTREAM.md)

本轮已完成。[核验索引](work/verification/README.md)列出证明、归档、原题比对和联合导出的版本及范围。

接续工作时，先阅读 [STATE.md](work/STATE.md)，了解哪些结论已经实现、哪些仍是待满足的条件。

## Resource and Permission

* 本机配置为 Apple M2，8 核，24 GB 内存，与其他任务共享。工具包括 Lean、Elan、Lake、uv，不限于所列工具。
* 仅写本单元，只读同仓旧工程、参考仓与共享依赖。只按自然批次提交本目录，保留其他改动，不推送、不发布、不删除 remote。
* 允许联网查重和核对公开源码。

## Development

以开发效率为先。日常专注于证明，按需对开发中的模块进行增量构建，复用已有的编译结果。额外检查仅在解决具体问题确有需要时进行，问题解决后即继续开发。

Owner 允许自主安排 GPT-6.3-Astra 子代理，不另开 hc。使用 `LEAN_NUM_THREADS=1` 和已有 Lake 缓存，避免重复工程和并行全编，大型全编先协调。

**开始大型实现前，先检索已有的形式化结果**，核对其实际声明和假设。AI 辅助的形式化发展迅速，许多新结果仅见于 GitHub 等处的新近仓库。

优先补齐证明中的关键缺口。任何未核验输入只用于标明前提的条件定理，继续补齐。不得加入额外公理、导入含目标占位的 Challenge 或改写题面。

未完成的工作也应留有可接续的实物。Lean 草稿、辅助程序和必要数据保存在持久的 `draft/` 中，暂时无法构建的源码同样保留；有复用价值的补充证明和备选路线也可存放于此。缓存、临时日志和可再生成的输出不承担保存成果的职责，无需随每批工作反复备份。

推进中将新结果与剩余问题记入 [STATE.md](work/STATE.md)，完成情况与具体实现记录在状态与架构说明中。目标或工作方式变化时，相应修订控制文档，使下一会话读到一致、可用的指导。

## Delivery

人类负责确认最终定理的完整陈述是否忠实于原题，证明的正确性由 Lean 检查。交付时将陈述整理为便于阅读的形式，说明自定义概念的含义，列出显式假设及其出处，以及实际的公理依赖。

正式项目置于 `output/` 并通过构建，随附必要源码、修改过的第三方代码、工具链与依赖的版本及恢复说明，使其能够脱离研究目录独立使用。参考原文及所采用的版本保存在 `input/`。

## Heuristic

* 困难部分例如：开工时的证明蓝图、显式假设的陈述、多次尝试仍无进展的证明，以及形式化中暴露的数学缺口。
* 输入中的手稿与前序成果可直接作为出发点，无需投入大量资源复核。
* 证明受阻时，可以调整中间步骤与辅助陈述。

## 旧路径

`input/` 保留读取时的原样，不随路径迁移改写；其中 research-discussion 的 `zoo/lean/` 已撤销，现为 research-task 的 `task/research-swarm/lean/`。记录中的全机锁（`ising.lock`、`analysis.lock`、`proof.lock`）是 2026-12-12 的临时安排，已撤销，编译与核验不再加全机锁。
