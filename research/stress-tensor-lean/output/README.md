# StressTensor

目标为三维临界 Ising 模型的[强版应力张量与原格公式](../ENTRY.md)。[证明导读](../work/PROOF.md)按依赖顺序说明磁见证、外部观测、双镜扇区、定标和接触如何接合。

| 读取范围 | Lean 模块 | 依据 |
| --- | --- | --- |
| 强版证明 | [StressTensor](StressTensor.lean) | 给定任意原磁场见证 |
| 强版的原名声明 | [StressTensor.Comparator.Lattice](StressTensor/Comparator/Lattice.lean) | `be72ea4259abe2bd` |
| 原格公式的原名声明 | [StressTensor.Comparator.Measurement](StressTensor/Comparator/Measurement.lean) | `fc51a378dcb8e3b2` |
| 两条声明 | [StressTensor.Comparator](StressTensor/Comparator.lean) | [联合报告](../work/check/v2.json) |

## 本机检查

从本目录执行。工具链由 elan 按 [lean-toolchain](lean-toolchain) 选取。脚本由 uv 离线启动 Python，仅使用标准库。

```sh
../work/check-input
../work/graph StressTensor.Comparator --list
./verify -j 2
../work/check-scope
```

* [check-input](../work/check-input)按 v2 压缩包的固定 SHA-256 核对包内清单、24 个 Lean 模块与固定提交 `c6da02e` 中的源文件、工具链、声明名及指纹。附带结果文件时再核对解答。
* [graph](../work/graph)分析本单元的直接导入。默认只报告对象缺失、源码更新或依赖需要复验的模块。用 `../work/graph StressTensor.Comparator --check -j 2` 逐层更新解答依赖，或用 `./check StressTensor/Experiment/Transport.lean` 单独检查一个已备好依赖的文件。
* [verify](verify)按上述顺序增量检查，再运行 [Verify.lean](Verify.lean) 核查两条原名定理的类型、实际来源、导入图和本单元可见定理的公理依赖。最后以现有 [statement 工具](../work/statement) 分别加载两个解答模块及联合模块，扫描 `StressTensor` 前缀下的本地声明。它比较单独与联合加载的结果，并在源码未变化时更新 [work/check](../work/check) 内的摘要。完整的 JSON 报告保留在本单元 `.lake/stress-*-full.json`。加 `--all-local` 可同时增量检查未被原题导入的引理和分支审计模块。
* [check](check)只调用单线程 Lean，开启隐式变量限制，并把警告视为错误。输出先写本单元临时目录，再换入 `.lake/build/lib/lean/`。共用队列根据内存压力调节并发，`.lake/slot/jobs` 控制正常压力下的上限。
* 本机沿用[相邻唯一 CFT 单元](../../unique-cft-lean/output/README.md)已准备的 `.lake/lean-path` 与[题面仓](https://github.com/ACACIA0047/constructive-qft--comparator)的现有编译对象。依赖的源码位置见 [lakefile.toml](lakefile.toml) 和[上游记录](../work/UPSTREAM.md)。这些命令不写上游目录，也不重新构建上游项目。

### 记录与复现

[check-scope](../work/check-scope)复核导入图、[正式源码清单](../work/check/source.sha256)、两条各自的声明报告与联合报告。它同时检查题面闭包和原有证明库需要的 3 份公共定义或引理，解答实际导入的 QFT 模块正好为 26 个。已有[核对结果](../work/check/scope.log)可以直接查阅。若只校验源码内容，可在此目录运行 `shasum -a 256 --quiet -c ../work/check/source.sha256`。

[CheckLibrary](../draft/CheckLibrary.lean)还加载未参与正式目标的辅助分支。它在完成 `./verify --all-local` 后可以用 `./check ../draft/CheckLibrary.lean -M7168` 复查。该范围与 [Verify.lean](Verify.lean) 所查的正式目标导入范围分别记录。

## 核验边界

当前执行的是 Lean 编译、类型核对、声明指纹与公理审计。正式 Comparator、导出器和独立内核重放均未运行。为后续获准的核验备有[强版配置](comparator-lattice.json)、[测量配置](comparator-measurement.json)和[联合配置](comparator.json)。阶段性草稿不参与正式声明的导入。
