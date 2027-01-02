# 复用与检索范围

2026-12-12 UTC。检索对象是三维最近邻临界自由态、固定高斯方差单位、同列 OS 矩和非高斯边缘的 Lean 证明。先核对 research-task 的 [task/research-swarm/lean/](https://github.com/ACACIA0047/research-task/tree/main/task/research-swarm/lean) 中四份只读评估，再查本机公开源码索引、各项目公开分支及所列源码。没有在这些检索结果中发现可整项直接替代的同声明证明。检索不覆盖未公开或未编索引的工作，不据此判断首创。

| 本机评估 | 读取时 SHA-256 |
| --- | --- |
| [review/partial-lattice.md](https://github.com/ACACIA0047/research-task/blob/main/task/research-swarm/archive/lean/review/partial-lattice.md) | `625ab332e6bffaf7dab3f93eb21e7a29e31ace886c1b5ba4f5a0963f41456186` |
| [review/upstream.md](https://github.com/ACACIA0047/research-task/blob/main/task/research-swarm/archive/lean/review/upstream.md) | `61e75796d244eafd68ecc8ffda6acd00d3699314961c2f0b0cac18743d912866` |
| [screen/upstream.md](https://github.com/ACACIA0047/research-task/blob/main/task/research-swarm/archive/lean/screen/upstream.md) | `0e6577c52de2f997ecb5f0f08befe58751c44301457fb4d0ccdabbfb7bbc90b4` |
| [screen/lattice.md](https://github.com/ACACIA0047/research-task/blob/main/task/research-swarm/archive/lean/screen/lattice.md) | `9d02d83324c3eabb87f26bd5c5d3d008352cf360c011890b6dfd77342739068e` |

## 实际依赖

* [A、B@d683008](https://github.com/TheorySwampland/three-dimensional-ising--lean/tree/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output) 的临界态、选列、紧性、矩收敛、非零 OS 见证、远距核和截断估计沿用原证明。[Detection](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output/NonGaussianQFT/Detection.lean) 的 `exists_fourthTangent_of_deficit` 保留抽取映射。两项格点前提由 `CriticalState.hasSupervolumeSusceptibility` 和 `CriticalState.hasFourthCumulantBound` 给出。
* [PositiveFourth@90bf29f](https://github.com/TheorySwampland/three-dimensional-ising--lean/tree/90bf29fe63ea8bdc8c07896cf9082d7ee2d4be45/research/positive-fourth-lean/output/PositiveFourth) 的 `FourthTangent.changeUnit` 携带同列弱收敛、各阶矩收敛、单位方差与 OS 条件。`BubbleScales.strictFourth` 要求同列泡和界，`FourthTangent.negativeSeparatedFourth` 给非负且支撑分离的严格见证。`PositiveFourthLimit.not_gaussian` 可指定归一化探针本身，排除任意均值及任意非负方差的实高斯律。最终的 `exists_positiveFourth_all_probes` 没有导出未来易感率比。因此[选列桥](../output/AtlasTangent/Selection.lean)只在该版 Selection 的见证抽取处多保留一个投影，沿相同的抽取映射获得远距界。没有重新证明 A 或 B。
* [Gaussian Field 的 Hermite 张量](https://github.com/mrdouglasny/gaussian-field/blob/1283a2721377a36e80672799fcc1f69a494c8ea0/SchwartzNuclear/HermiteTensorProduct.lean) 在 A 已移植到 Lean 4.37.0-rc1。取 `schwartzHermiteBasisNd 3 0`，处理欧氏空间与函数坐标的等价、参数伸缩和常数归一。原版 Lean 4.33.0-rc1，[Apache-2.0](license/gaussian-field.txt)。
* [OpenAI 的 DSS 比较](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Probability/Ising/Influence.lean#L260-L263) 针对有限顶点集、非负耦合与任意实外场。B 已移植四个模块，[原有修改记录](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output/vendor/openai-math/ORIGIN)随源码保留，未再次复制证明。OpenAI 版 Lean 4.34.1，数学库 `d13f23b7`，[Lean 源码 Apache-2.0](license/apache-2.0.txt)。
* [A、B 的依赖说明](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output/SETUP.md)列明其余移植。有限格 [Atlas](https://github.com/Deicyde/atlas-lean/tree/035e1808ca0c8983682b74153a02628d616d77ce)、[Bochner](https://github.com/mrdouglasny/bochner/tree/58405ecd328cf8383a1c0b53d37605fe61a0b3f6)、[Hilbert6](https://github.com/hilbert6/hilbert6/tree/833d80ea0ab6792a5b1ee1b013310f45c1c27d1e) 和 [OSforGFF](https://github.com/mrdouglasny/OSforGFF/tree/fef84a82937dfd2bb7f672108a72da329d3ef0fd) 采用 Apache-2.0。Zhongpu Qiu 的[旋转证明](https://github.com/whyihaveyou/rp-rotation-lean/tree/d356bb2f5c5a5966d608cc900ccd372c81373389)为 [CC BY 4.0](license/rp-rotation.txt)。原作者署名、来源、版本和修改说明随 A、B 的 `vendor/` 和对应模块保留。

## 对照项目

| 源码 | 核实的条件与不直接采用的理由 |
| --- | --- |
| [OpenAI Gaussian](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Analysis/Triangular/Schwartz/Gaussian.lean#L64-L70) | `gaussianSchwartz` 用实内积空间的范数。Atlas 坐标用积空间的上确界范数，仍需欧氏坐标转换。A 的 Hermite 模块已在同一工具链提供所需三维测试。 |
| [Anthropic formal-math](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/README.md) | 六个项目独立锁版本，仓库标注 Apache-2.0。其 lattices 研究数论格与算法。未找到临界自旋场或对应 OS 条件的接口。 |
| [DeepMind IsingCorrelation](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Probability/StatisticalMechanics/IsingCorrelation.lean#L583-L589) 与 [SchwartzGaussian](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Probability/Distributions/SchwartzGaussian.lean#L978-L991) | Lean 4.36.0，数学库 `fc4f59e5`，Apache-2.0。前者在有限铁磁图、非负逆温度与受控外场下比较关联。后者用一维实 Schwartz 空间到 $L^2$ 的算子构造高斯律。两项均不提供所需的三维临界子列或其聚类。 |
| [phasetr Cluster](https://github.com/phasetr/ising-model/blob/bb1a2dd19c8b70f33201daf130729ddb4790b66f/IsingModel/AmbientLattice/TruncatedFunctions/Cluster.lean#L43-L65) | Lean 4.29.0，未在仓库根找到统一许可。`clusterProperty_of_summable` 以格点截断二点可和为条件，结论是格点二点远移。此处要证明极限场任意两个多项式的聚类。 |
| [ReflectionPositivity](https://github.com/mrdouglasny/reflection-positivity/blob/1cf718319c8f3b6ff3724a1a5781110aa9fc0630/ReflectionPositivity/Abstract.lean) 与 [OSforGFF 聚类](https://github.com/mrdouglasny/OSforGFF/blob/fef84a82937dfd2bb7f672108a72da329d3ef0fd/OSforGFF/OS/OS4_Clustering.lean#L576) | 前者 Lean 4.30.0，文件头注明 Apache-2.0，给抽象实反射形式。A 的时间镜面定理已经匹配复系数多项式。后者 Lean 4.33.0-rc1，聚类使用正质量高斯自由场条件。 |
| [Qiu 现版](https://github.com/whyihaveyou/rp-rotation-lean/blob/371626b2359e5b23be0e87f1473fa389364db8a7/README.md) | Lean 4.34.0-rc2，CC BY 4.0。其立方格定理针对易感率归一的二点旋转不变性。A 使用上述较早的固定版本中的四个论证，已取得本项所需的各阶不变性。 |

[传递公理检查](../work/verification/lean.txt)覆盖两条最终证明和实际调用的关键声明，包括上述 Hermite 和 DSS 接口。表中的对照项目只作题录或源码核查，未作为本项的独立核验结果。最终适用的依赖版本以[依赖清单](dependency.json)和 [Lake 锁文件](../output/lake-manifest.json)为准。
