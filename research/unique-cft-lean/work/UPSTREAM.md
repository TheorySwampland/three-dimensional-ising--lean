# 外库复用

复查时间为 2026-12-15。先查 [QFT Comparator 清单](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/REPOSITORY.yaml) 与 [Atlas Comparator 清单](https://github.com/ACACIA0047/research-atlas-comparator/blob/main/REPOSITORY.yaml)。本轮两份清单按上游 URL 合并为 70 项。再查 [lean-index-qft](https://github.com/mrdouglasny/lean-index-qft) 与各上游源码。清单用于定位候选。所有引入的结果均须在本地工具链核验。

## 直接依赖

* [Ising I](../../ising-i-lean/output/README.md) 提供临界态、方差归一化紧性、任意非零弱极限的非高斯重建与分离核。依赖树还包含本仓库的早期工程。保留相同 `CriticalState`、`FieldLaw` 与 `WightmanFamily 2`。
* 通过 [QFT Comparator](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/AGENTS.md) 与本机共享的 [OSReconstruction](https://github.com/xiyin137/OSreconstruction) 和 [GaussianField](https://github.com/mrdouglasny/gaussian-field) 使用场论定义、重建、测试函数拓扑及谱表示。以 [setup](../output/setup) 所解析的工作树和本机 `lean-toolchain` 为准。
* [有限矩阵单位](../output/UniqueCFT/Analysis/MatrixUnitSystem.lean) 节选 [openai/math 的 MatrixUnits.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/Analysis/FactorGeneration/MatrixUnits.lean)，原文件 SHA-256 为 `4cf579709611cbc195e512252f784d955e5c48816a52ebd0553b098f36d1e3c7`。保留矩阵表示、代数、等价、有限维及包含判据，改为具名模块与本地命名空间。见 [Apache 2.0 许可](../output/license/openai-math.txt)。[FiniteUnits](../output/UniqueCFT/Entropy/Planar/FiniteUnits.lean) 用强星逼近和有限维点态闭性证明双交换子等式，再用上述矩阵表示构造内部因子。消费者为 [平面网矩阵逼近](../output/UniqueCFT/Entropy/Planar/Matrix.lean)。这两个输入在本机均以 `-DwarningAsError=true` 独立编译通过。

## 对照

* [OpenAI 极分解](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/Analysis/Commutator/PolarDecomposition.lean) 在本机也能独立编译。下游用到的核与支撑关系见[本地证明](../output/UniqueCFT/Entropy/Planar/Basis/Polar.lean)。
* [PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/OperatorAlgebraClassification/TomitaModularTheory.lean) 的模算子表示、本地 [Tomita](../output/UniqueCFT/Conformal/Modular/Tomita.lean) 与 [QIQT-H](https://github.com/kaplan196883/QIQT-H) 所用的对象和依赖不同。实际信息量要允许任意对易伙伴。本工程使用[一般链式法则](../output/UniqueCFT/Conformal/FiniteChain/Result.lean)。详见 [gaussian 的接力](handoff/gaussian.md)。
* 格点与代数还可复查 [phasetr/ising-model](https://github.com/phasetr/ising-model)、[LocalAlgebrasLean](https://github.com/etjoa002/LocalAlgebrasLean) 和 [reflection-positivity](https://github.com/mrdouglasny/reflection-positivity)。核对时注意格点边界条件、Gibbs 律与归一化、局部代数的生成方式以及 Hilbert 空间是否一致。

## 复查

从 `output/` 可运行以下检查。全部上游源码只读。临时检索文件位于 `.lake/survey/`，供查证使用，不在 Lean 路径上。

```sh
./check UniqueCFT/Analysis/MatrixUnitSystem.lean -DwarningAsError=true
./check UniqueCFT/Entropy/Planar/FiniteUnits.lean -DwarningAsError=true
LEAN_NUM_THREADS=2 lake --no-cache build +UniqueCFT.Entropy.Planar.Matrix
```
