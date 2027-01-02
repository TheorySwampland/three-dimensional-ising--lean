# 上游核对

2026-12-12 UTC 核对本机评估 [research-task 的 task/research-swarm/lean/review/upstream.md](https://github.com/ACACIA0047/research-task/blob/main/task/research-swarm/archive/lean/review/upstream.md)、公开源码索引与固定版本的实际定理。下述三个公开项目的提交与当时本机索引一致。核对范围内未找到可直接提供同一三维 OS 极限律上全体非负非零实 Schwartz 测试严格性的 Lean 声明。该查重不主张首创。

## 直接复用

* 主依赖是 [nonzero-qft/output@d683008](https://github.com/TheorySwampland/three-dimensional-ising--lean/tree/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output)。B 的 [Detection](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output/NonGaussianQFT/Detection.lean) 给出 `FourthTangent`。它包含同列 OS 律的固定探针严格性和某组分离测试的非零性，并未在类型中保留泡和界。因此使用其中的 `CriticalState.exists_fourthTangent_of_deficit` 取回抽取映射，再由 `exists_bubble_bound_of_record` 沿映射取值。格点输入 `CriticalState.hasSupervolumeSusceptibility` 和 `CriticalState.hasFourthCumulantBound` 均已证明，前者只需某个比值无界。
* A 的 [CurrentStep](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output/NonzeroQFT/CurrentStep.lean#L142-L149) 提供任意重复标号的单步配对上界。它直接对应本题的 `boxExpectation`。现成 `ProbeMomentsConverge.abs_integral_prod_le_wick` 需紧支撑包络。为覆盖任意 Schwartz 尾部，本单元采用 A 的 `hasSum_cutoffSpinCorrelation`、`exists_realTensor` 和 `cutoffJointMoment_eq_mixedMoment`。B 的 `connectedMoment_four` 负责分拆约定。分离见证复用 A 的 `InsertionOS.exists_compact_envelope`。
* [OpenAI Ising](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Probability/Ising) 锁 Lean 4.34.1、mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`，Lean 部分 [Apache-2.0](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/LICENSE)。[DSS 比较](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Probability/Ising/Influence.lean#L260-L263) 对有限顶点集、逐项非负耦合与任意实外场成立，允许两点相同。[边表版本](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Probability/Ising/Main.lean#L49-L54) 通过该界得到。B 已在 [DSSVariation](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output/NonGaussianQFT/Deletion/DSSVariation.lean#L116) 使用四文件移植的协方差比较，见[逐文件记录](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output/vendor/openai-math/ORIGIN)。本项经 B 使用并在当前工具链检查 `DSS.covariance_le_zero_field`，未重复移植。

## 对照范围

* Google DeepMind [PaperLib](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) 锁 Lean 4.36.0、mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 和 [Apache-2.0](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/LICENSE)。[Lebowitz](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Probability/StatisticalMechanics/IsingCorrelation.lean#L578-L589) 在有限铁磁系统、$β\ge0$、$|h'|\le h$ 下比较两种外场的自旋乘积。[GHS](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Probability/StatisticalMechanics/GriffithsHurstSherman.lean#L408-L414) 给非负外场下三阶累积量的符号。[随机流切换](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Probability/StatisticalMechanics/RandomCurrent.lean#L937-L947) 的输入为有限多重图、实边权与两源集。已有 A 的带标号不等式和 B 的有限图估计直接匹配所需格点对象。未引入 PaperLib 或其可能的私有公理。
* [phasetr/ising-model](https://github.com/phasetr/ising-model/tree/bb1a2dd19c8b70f33201daf130729ddb4790b66f) 锁 Lean 4.29.0、mathlib `8a178386ffc0f5fef0b77738bb5449d50efeea95`，未定位到仓库级许可。[有限图四点界](https://github.com/phasetr/ising-model/blob/bb1a2dd19c8b70f33201daf130729ddb4790b66f/IsingModel/Inequalities/Lebowitz/LebowitzFour.lean#L215-L222) 及[热力学极限的截断四点界](https://github.com/phasetr/ising-model/blob/bb1a2dd19c8b70f33201daf130729ddb4790b66f/IsingModel/AmbientLattice/TruncatedFunctions/FourPoint.lean#L143-L163) 要求零场铁磁、四点两两互异，给出非严格界。格点求和含所有重合项，故未引入。
* 比较项按源码声明核对，未另编非依赖项目。实际使用的定理依赖见 [Lean 原始输出](../work/verification/lean.txt)。没有将未运行的上游公理审计计作本项核验。

## 恢复与许可

[依赖表](dependency.json)记录 11 个 Lake 包的锁定仓库、提交、子目录和原许可的 SHA-256，另列 A、B 随附的七项移植。许可原件按内容去重，`null` 表示未在相应包根找到统一许可文件，不推定另有分发授权。所有移植的版权、修改记录和前言随固定的 A、B 树保留。Atlas 原件含上游前言，Qiu 的旋转材料为 CC BY 4.0。

| 上游材料 | 随 A、B 固定的版本 | 许可 |
| --- | --- | --- |
| [Atlas](https://github.com/Deicyde/atlas-lean/tree/035e1808ca0c8983682b74153a02628d616d77ce) | `035e1808ca0c8983682b74153a02628d616d77ce` | [Apache-2.0 与前言](license/atlas.txt) |
| [Bochner](https://github.com/mrdouglasny/bochner/tree/58405ecd328cf8383a1c0b53d37605fe61a0b3f6) | `58405ecd328cf8383a1c0b53d37605fe61a0b3f6` | [Apache-2.0](license/bochner.txt) |
| [Gaussian Field](https://github.com/mrdouglasny/gaussian-field/tree/1283a2721377a36e80672799fcc1f69a494c8ea0) | `1283a2721377a36e80672799fcc1f69a494c8ea0` | [Apache-2.0](license/gaussian-field.txt) |
| [Hilbert6](https://github.com/hilbert6/hilbert6/tree/833d80ea0ab6792a5b1ee1b013310f45c1c27d1e) | `833d80ea0ab6792a5b1ee1b013310f45c1c27d1e` | [Apache-2.0](license/gaussian-field.txt) |
| OpenAI Ising | `231fff3d84657fd4e36282e32c099d048bbe6b68` | [Apache-2.0](license/apache-2.0.txt) |
| [OSforGFF 的 Laplace 积分](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output/NonzeroQFT/SpectralYukawaLaplace.lean#L1-L8) | `fef84a82937dfd2bb7f672108a72da329d3ef0fd` | [Apache-2.0](license/osforgff.txt) |
| [Qiu 的旋转证明](https://github.com/whyihaveyou/rp-rotation-lean/tree/d356bb2f5c5a5966d608cc900ccd372c81373389) | `d356bb2f5c5a5966d608cc900ccd372c81373389` | [CC BY 4.0](license/rp-rotation.txt) |
