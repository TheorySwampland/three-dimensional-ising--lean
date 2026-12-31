# 重启后的入口

2026-12-15 16:12 UTC。Owner 要求本轮在检查点停止，留待手动清理磁盘和重启。本端 t1gx 不重启机器，不开下一棒。重启后先读本工程 AGENTS.md、[ENTRY](../ENTRY.md)、[STATE](STATE.md)、[TEAM](TEAM.md) 及 [证明说明](PROOF.md)。

## 结果

* [原题](../input/Challenge.lean) 的首个声明 [exists_unique_cft_limit](../output/UniqueCFT/Comparator/Unique.lean) 已经无条件严格增量编译。模型入口 [unique_cft_limit](../output/UniqueCFT/Model/UniqueLimit.lean) 只需一个临界态。检查记录见 [编译](check/unique-incremental.log)、[公理](check/unique-axioms.log)、[联合审计](check/unique-verify.log)。当前任务剩正式核验，不需重开数学分组。
* 15:54 UTC 冻结的 8,224 个主证明模块是上述联合审计时的版本。Lake 已在该目录复用端值缓存并继续构建，[日志](check/unique-build.log) 停在 Owner 检查点。已完成模块的 trace 和对象仍在。原题正式 Comparator **未运行，未判定**。
* 16:08 UTC 工作树只改动了一个主证明文件 [PathSpatial](../output/UniqueCFT/Conformal/Deformation/PathSpatial.lean)。将相同配对先在一般内积空间证明，避免内核在两种庞大的具体报告结构间作定义相等判断。引理及题面类型不变。[单文件及直接调用者](check/pair-incremental.log) 严检通过。还需在优化版上重做 Lake 增量和联合公理检查。不能拿优化前的结果代替。
* [旧版共形单题](check/resume-conformal.json) 已通过构建、导出、声明对比和公理检查。Owner 授权在检查点停工，默认内核重放因此中止，报告为 failure，见 [简表](check/t1gx/stop-judgement.txt)。该内核没有可续跑的中间状态。保留旧导出，但主目标和优化后辅助题都应从新源码生成各自的正式导出。旧的两个辅助题 accepted 不覆盖本题。

## 保留范围

保留整个本单元，包括隐藏的 `output/.lake`、所有在用缓存和快照、`work/check`、`work/handoff`、`draft`、`input` 及未提交源码。上游 Ising I、constructive-qft--comparator、OSReconstruction、GaussianField、mathlib 的工作树和缓存也须保留。不要只从 Git HEAD 恢复。所有重启所需文件均在持久目录。

* 主证明冻结根由 `output/.lake/freeze-unique-source` 指向 `output/.lake/snapshot/unique-source-5xkczdtb`。旧清单为 [unique-source.sha256](check/unique-source.sha256)，用于旧目录。新工作树清单为 [stop.sha256](check/t1gx/stop.sha256)，从本单元根目录校验。
* 共形单题导出为 `output/.lake/resume-conformal.export` 及 `output/.lake/interrupted/conformal.export`，摘要见 [conformal-export.sha256](check/conformal-export.sha256)。不要用它们核验主定理。
* [内核诊断](check/kernel/) 仅定位开销。三个只读采样给相同遍历深度，七个候选中 `box_input_pairing` 的单独测试超过预算。优化版及小引理的局部检查见 [pair-all.log](check/kernel/pair-all.log)。这些测量不产生 Comparator 判定，也不在正式证明中导入。

## 继续核验

先核对磁盘、源码和输入。以下命令仅在 Owner 重启后允许继续工作时使用。由单一主端运行，保留旧目录。无需依赖系统临时文件或既有终端。

```sh
cd /Users/Reiko/Project/Research/Lean/three-dimensional-ising--lean/research/unique-cft-lean
shasum -a 256 -s -c work/check/t1gx/stop.sha256
cd output
df -h .
log="$PWD/../work/check"
base="$(cat .lake/freeze-unique-source)"
(cd "$base" && shasum -a 256 -c -s "$log/unique-source.sha256")
(cd ../../../../../constructive-qft--comparator && shasum -a 256 -c -s "$log/../../input/comparator.sha256")
```

[题面清单](../input/comparator.sha256)对应题面仓提交 `c6da02e`。题面仓已更新时，在该提交的独立检出中核对。

用主证明检查点的缓存派生优化版。现有 `work/freeze` 使用 APFS 克隆，避免物理复制整个缓存。第一次生成后重试时直接用指针中的目录，不再生成。不要先把旧版另跑到底。

```sh
if ! test -f .lake/freeze-unique-final; then
  ../work/freeze unique-final UniqueCFT.Comparator.Unique --config comparator-unique.json --base "$base"
fi
final="$(cat .lake/freeze-unique-final)"
(cd "$final" && LEAN_NUM_THREADS=1 lake --no-cache build +UniqueCFT.Comparator.Unique > "$log/unique-final-build.log" 2>&1 && shasum -a 256 -c -s "$log/unique-final.sha256")
```

确认退出码成功并检查日志末行。冻结目录不包含聚合分支，单独在其中审计主入口，在原工作树检查聚合。随后单独执行主题正式 Comparator。不要把两套大导出或重放并行。此处的无沙箱参数是可信本地 macOS 用法。

```sh
(cd "$final" && LEAN_NUM_THREADS=1 lake --no-cache env lean -j1 -DwarningAsError=true "$log/UniqueAxioms.lean" > "$log/unique-final-axioms.log" 2>&1)
./check Verify.lean -DwarningAsError=true > "$log/unique-final-verify.log" 2>&1
(cd "$final" && LEAN_NUM_THREADS=1 lake --no-cache comparator --config comparator-unique.json --inadvisably-no-sandbox --json > "$log/unique-final.json" 2> "$log/unique-final.err")
```

同时核对退出码、JSON 总判定、完整命名空间、题面比较、允许公理及 Lean default。只以正式 accepted 为通过。保留完整报告与摘要。如需续核共形辅助题，等主题验证后用同一优化源码及 `comparator-conformal.json` 单独运行。不要改题或输入，不发布，不启动应力与纯幂工作。
