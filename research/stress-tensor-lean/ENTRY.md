# 三维临界 Ising 应力张量

[接续状态](work/STATE.md) · [固定输入](input/README.md) · [证明导读](work/PROOF.md) · [增量检查](output/README.md) · [分工](work/TEAM.md)

2026-12-20，Ising III 在解答 `19856709` 和题面 `85251e62` 上通过了[云端全量编译与验收](work/STATE.md#ising-iii)。[总装入口](output/StressTensor/IsingIII/Assembly/Main.lean)包括 `from_critical`、`exists_critical` 和 `from_limit`。

## v2

[强版](output/StressTensor/Comparator/Lattice.lean)和[原格读数](output/StressTensor/Comparator/Measurement.lean)已分别按原名实现。两条声明通过 Lean 编译和[声明指纹核对](work/check/v2.json)，[联合公理审计](work/check/verify.log)只列出 `propext`、`Classical.choice` 和 `Quot.sound`。正式 Comparator 和独立内核重放均未运行。

## 任务

以下两条声明的原名和指纹取自[v2 核验记录](work/STATE.md#v2-阶段记录)。[现行题面](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/QFTModel/Ising3D/QuantumFieldTheory/StressTensor/Challenge.lean)将第一条改名为 `exists_stress_tensor`。本页的核验结论仅适用于[固定输入](input/README.md)。

* [强版实现](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/QFTModel/Ising3D/QuantumFieldTheory/StressTensor/Challenge.lean#L19-L21) `exists_stress_energy_tensor`，指纹 `be72ea4259abe2bd`。对每个临界态及任意满足唯一 CFT 四项合取的见证，证明存在唯一一对正的、与格距无关的一圈模板定标常数。同一插入须满足[十四项性质](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/QFTModel/Ising3D/QuantumFieldTheory/StressTensor/Definition.lean#L22-L37)，包括所有可重叠磁窗的一般速度 Ward 恒等式、全正实格距下任意有限组互离混合点核、联合反射正、守恒、维数三自旋二共形初级性和精确定标的二点及三点式。唯一性只针对该模板的常数。
* [原格读数](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/QFTModel/Ising3D/QuantumFieldTheory/StressTensor/Challenge.lean#L30-L34) `tendsto_lattice_stress_coefficient`，指纹 `fc51a378dcb8e3b2`。给定上述强版的实际见证，证明轴向磁二点和剪切二点最终严格正、剪切磁磁相关最终非零，格点维数趋于同一个 Δ，纯原格公式 (C) 趋于同一个 C。这条证明只使用给定的强版见证。

## 接续

* 从[唯一 CFT](../unique-cft-lean/ENTRY.md)及 [Ising I](../ising-i-lean/ENTRY.md) 的已证引理接续。题面直接给定磁场见证，无须重做唯一 CFT 的存在证明。
* [固定定标](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261212-ising-trace-ward/unit.md)和[单次插入](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261212-ising-trace-ward/mixed.md)所需的前提由本单元逐一证明。[总装](output/StressTensor.lean)的输入只含原磁场见证。
* 仅在本单元内写入。现有解答、上游缓存、冻结题面、Comparator 和两个公开仓均只读。Owner 已授权并行及增量编译，2026-12-17 02:43 UTC 起本机优先应力证明。各分支只写所分文件，共用 `output/check`。日常协调由 t1fw 接手，题面与 t1hv（原 t1hr）对齐。不对外发布。
* [联合导出](output/StressTensor/Comparator.lean)只导入两条解答。阶段性检查在 `draft/`，最终核查入口是 [Verify.lean](output/Verify.lean)。
