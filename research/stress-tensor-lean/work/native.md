# 原生应力窗口

[研究单元](../ENTRY.md) · [二点形状与守恒](two-point.md) · [主接口](../output/StressTensor/Native/Main.lean) · [公理审计](../output/StressTensor/Native/Verify.lean)

## 接口

`StressTensor.Native.exists_unit_pair h hl hμ hcf hr` 以题面磁见证 `h`、方差归一化律 $\eta$ 的全极限和子列极限、共形场及 [奇分母反射误差](../output/StressTensor/Native/Cut/Main.lean) `hr : Cut.MirrorLimit ν z` 为输入。输出同一个 [Shape](../output/StressTensor/Native/Shape.lean) 及 [UnitPair](../output/StressTensor/Lower/Radial/Separated.lean)，对所有对称极化和两条正、紧支、互离的外磁窗成立。指定方差探针时直接用 `Native.probe_unit_pair h p ha hr`。窗口形状不预设点插入、伸缩特征值、非零性或最近邻模板极限。

物理磁律 $\mu$ 和方差律 $\eta$ 由 [Probe.law](../output/StressTensor/Probe/Law.lean) 关联。令 $c$ 为磁场探针在 $\mu$ 下的标准差。外侧三角测试在物理单位中取 $c^{-1}f$，两条物理磁腿的响应为 $c^2$ 乘以窗口在 $\eta$ 下的读数。换单位分别由 [Fourier.Physical](../output/StressTensor/Native/Fourier/Physical.lean) 和 [Fourier.Pair](../output/StressTensor/Native/Fourier/Pair.lean) 核验。

## 前提消除

* [有限仿射源](../output/StressTensor/Native/Cut/Source.lean)是实际平移后的截断单元的加权和。`source_pair` 对任意平方可积格点测试给出与 `Affine.cut` 的等式。固定相对宽度时由 [Bound](../output/StressTensor/Native/Cut/Bound.lean) 保证整源的二阶矩有界。
* [实三角测试稠密性](../output/StressTensor/Native/Fourier/Probe.lean)对任意磁场律和任意区域成立。正负两部分定义的有限测度在所有有限组观测上相同，因而外侧投影唯一。[弱抽取](../output/StressTensor/Native/Fourier/Limit.lean)和[内域局域性](../output/StressTensor/Native/Fourier/Local.lean)将读数延拓至外侧全部实 $L^2$。
* 相对宽度趋零时只需外侧泛函统一有界。[投影估计](../output/StressTensor/Native/Cut/Estimate.lean)将半边长 $1/4$ 以内的源预测到半边长 $1/2$ 的壳。[统一界](../output/StressTensor/Native/Cut/Operator.lean)复用 `Affine.BoundedCut.fixed`。截断半径用[整数上取整](../output/StressTensor/Native/Cut/Family.lean)，先取细网格极限。
* [对称无迹化](../output/StressTensor/Native/Cut/Project.lean)和[共同子列](../output/StressTensor/Kernel/Shape/Limit.lean)给出同一个窗口。实际 [Local.stage_moments](../output/StressTensor/Local/Outer.lean)、[Affine.bump_bound](../output/StressTensor/Affine/Main.lean) 和 [Affine.centered_experiment](../output/StressTensor/Affine/Centered.lean) 均已接入。[双窗极限](../output/StressTensor/Native/Cut/Pair.lean)等于 `Experiment.reading ν z`。镜反射比较单独由 [Rational.Limit](../output/StressTensor/Native/Rational/Limit/Combine.lean) 接入，主接口显式保留 `hr`。

## 后续用途

[Scale](../output/StressTensor/Native/Scale.lean) 将固定形状在任意球外的读数表示为球面向量平移和伸缩后的内积。[Extraction](../output/StressTensor/Extraction/Response.lean) 取能量三的分量构造 [Response](../output/StressTensor/Native/Basic.lean)。响应的 [data](../output/StressTensor/Native/Data.lean) 与给定磁槽组成同一场上的立方壳族。[Coherent](../output/StressTensor/Native/Coherent.lean) 的局域性和一致性只需要磁场极限，因而可以先做双磁腿检测。[Reading](../output/StressTensor/Native/Reading.lean) 和 [Remote](../output/StressTensor/Native/Remote.lean) 给出检测后两通道的单位方向和正配对。两个单位代表在第三轴相距一、半径和不超过一时配对为一。

[Strong](../output/StressTensor/Native/Strong.lean) 另给单槽强极限的充分判据，仍需外磁柱标量收敛及内层壳的预测方差界。它没有被用来证明上述原生窗口或其正配对。

## 核验

在 `output/` 对各模块使用 `./check StressTensor/Native/<路径>.lean`。截至 2026-12-17 04:03 UTC，除独立协作的 `Rational/` 外，本分支四十个文件逐一通过，`Native/Verify.lean` 所列二十六项只使用 `propext`、`Classical.choice`、`Quot.sound`。这是分支的增量检查，主命题的整体核验由主端记录。
