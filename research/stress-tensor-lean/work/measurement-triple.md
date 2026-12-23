# 原格磁三点读数与应力方向下界

## 原格读数

[Measurement.Triple](../output/StressTensor/Measurement/Triple.lean) 在给定 `HasSeparatedLimit ν z ℓ K` 与 `HasMagneticThreePoint Δ K` 时证明

$$
\frac{n^3 z(1/n)^2 M_n}{\ell_D} \longrightarrow \frac{3\Delta}{\pi}2^{-2\Delta}.
$$

取应力点为原点、磁点为第一轴两个反足点。负的对角差极化抵消原格模板的负号。格距 $1/n$ 下最近格点恰是 $\pm ne_1$。当 $\Delta,\ell_D>0$ 时，$M_n$ 最终严格为正。再除以同一格距的磁二点极限，得到 $n^3 M_n/(\ell_D q_{2n})\to3\Delta/\pi$。[Formula](../output/StressTensor/Measurement/Formula.lean) 合并两个原格读数。这里输入的三点性质由强版的见证给出。[Triple.Shear](../output/StressTensor/Measurement/Triple/Shear.lean) 另从已定号的三点核给出两种极化的分离负响应窗。

## 定标前的方向

[Lower.Main](../output/StressTensor/Lower/Main.lean) 的 `direction` 从给定磁场见证、实际方差切线上的共形律、径向窗 `Q : Native.Shape hμ` 和该窗的局部仿射响应条件，得到同一径向窗的交叉分量在第三级的非零方向。这里不使用磁三点系数、微观应力壳收敛或双镜单重性。[原稿应力下界](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261211-scale-rigidity/mirror/stress.md#每层都有一条已知方向)对应 `shell_identity`。在任何 $0<r\le R$ 上，`sharp_transfer` 给出传到外球的算子上界 $(r/R)^3$ 及达到该值的内球单位矢量。

* [Velocity](../output/StressTensor/Lower/Velocity.lean)、[Pair](../output/StressTensor/Lower/Pair.lean) 构造旋度截断速度和相距 $20R$ 的非负磁窗。速度在近窗为第一轴平移，在远窗为零。应变与两磁窗支撑的距离均大于 $2R$。
* [Response](../output/StressTensor/Lower/Response.lean) 用磁二点核的纵向严格导数和分部积分证明正响应。[Frame](../output/StressTensor/Lower/Frame.lean) 用单个交叉极化的五次正交变换展开任意无迹对称矩阵。[Detection](../output/StressTensor/Lower/Detection.lean) 获得非零外侧双窗配对。
* [Scale](../output/StressTensor/Lower/Scale.lean) 和 [Estimate](../output/StressTensor/Lower/Estimate.lean) 用磁场二次及四次矩的精确伸缩消去磁场单位，推出 $\inf_{R>0} R^3\|Q_R w_R\|_2>0$。这个下界只需 `Linear`、`ShearOrbit`、`Reads` 与磁场性质。[Principal](../output/StressTensor/Lower/Principal.lean) 再用 `Shear.LocalReading` 推出跨半径相容性和传递下界。
* [Radial.Main](../output/StressTensor/Lower/Radial/Main.lean) 的 `reads_of_witness` 把 `Reads` 归约为[原点单位窗、平移伸缩、分离平移响应](../output/StressTensor/Lower/Radial/Separated.lean)与[双窗局部有限阶](../output/StressTensor/Lower/Radial/Recover.lean)。输入只涉及两枚非负、互不相交的外磁窗。亦可由 `reads_of_integrated` 直接接收应变的积分窗极限。
* [Radial.Exterior](../output/StressTensor/Lower/Radial/Exterior.lean) 用 [Extraction.Window.limit](../output/StressTensor/Extraction/Main.lean) 与有限极化展开，把单个径向窗的外侧强收敛推广到平移窗的积分。[Radial.Detector](../output/StressTensor/Lower/Radial/Detector.lean) 因而对任意两种通道的正分离检测窗给出 $S(2,H,f)=c^2 B.\mathrm{value}$。该式只需同一单位窗、相似律和中心 $1/4$ 闭球上的局部有限阶。
* [Radial.Affine](../output/StressTensor/Lower/Radial/Affine.lean) 把实际仿射切断读数写成固定网格上的有限张量采样。[Double](../output/StressTensor/Lower/Radial/Double.lean) 和 [DoubleOrder](../output/StressTensor/Lower/Radial/DoubleOrder.lean) 保留两层最终量词，利用 Baire 可测集和平移将逐测试极限提升到有限阶。[Radial.Scales](../output/StressTensor/Lower/Radial/Scales.lean) 的 `affine_limit` 因而直接适用 `Ward.scales`，无须预设内层极限或网格对角速度。
* [Radial.Experiment](../output/StressTensor/Lower/Radial/Experiment.lean) 直接对同一个 `Experiment.reading ν z` 应用双尺度有限阶定理。逐测试分离极限 `OnSeparated` 给出 `experiment_regular` 和 `detector_local`。用同一 `UnitPair`、`PairSimilarity` 和分离平移式，`experiment_reads` 恢复应变外窗读数。对任一正分离检测窗，`experiment_detector` 给出原格场单位下的精确积分，`experiment_coarse` 再接 `Experiment.Centered` 得粗网极限。
* [Radial.Ward](../output/StressTensor/Lower/Radial/Ward.lean) 用固定 $R/2$ 距离和 $0<\omega<1$，证明足够小的物理格块宽度下磁腿切断与零切断逐格距相等。`separated_ward_full` 用一般 `Ward.Cancellation` 和 `Ward.ShearComparison` 推出预定标需要的分离平移式。只知道两窗无散速度上的网格消去时，可用 `separated_ward` 或 `separated_ward_zero`。

实际原点单位窗、相似律、网格消去和双尺度逐测试收敛需由具体仿射实验提供。本分支未单独证明这些实验条件或强版最终声明。

## 定标后的独立核算

[Window.Integral](../output/StressTensor/Lower/Window/Integral.lean) 的 `exterior_limit` 单独从 `Joint.StressAt`、实际磁场切线与非零物理弱极限，证明全正实格距的单应力双磁窗积分。只要求应力窗与两个磁窗分开，允许两磁窗重叠。磁场换算系数为 $c^2$，其中 $c$ 是物理场在方差探针上的标准差。[Window.Result](../output/StressTensor/Lower/Window/Result.lean) 可与已给定的单次极限相接。由于这里用了实际微观壳收敛，定标前的方向证明不调用这条路线。

## 核验

在本单元 `output/` 使用共享 `./check` 逐模块严格检查。复用已编译上游和兄弟分支的对象。以下两个审计模块列出的 34 项仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

```sh
./check StressTensor/Measurement/Triple/Verify.lean
./check StressTensor/Lower/Verify.lean
```

未单独执行 Comparator 或独立内核重放。
