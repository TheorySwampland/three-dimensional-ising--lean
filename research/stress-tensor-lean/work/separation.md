# 双镜轨道的独立分离

[主声明](../output/StressTensor/Separation/Main.lean) · [核查](../output/StressTensor/Separation/Verify.lean) · [原推导](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261211-scale-rigidity/mirror/independent.md) · [下游正锥](cone.md)

## 判定

`StressTensor.Separation.separated_matrix hμ hcf hΔ hx hy hm hi hm0 ho hw hn hp` 在真实磁点矩阵元上证明原推导 (1) 到 (2)。`hμ` 是任意共形磁场的子列标度极限，`hcf` 给出共形性，`hΔ` 为 $0<\Delta$。`hx`、`hy` 只要求两端具有径向能量三。`hm`、`hi`、`hm0` 要求磁向量具有能量 $\Delta$、在每个平面反射下不变、非零。窗口 $X$ 开、在第一象限内且非空。在 $X$ 中任意多组非单位同位配对的矩阵元都消失时，第一象限内任意多组端点互离的配对矩阵元也消失，包括单位元配对。

这里仅证明双镜分离。窗口中的消失条件由[正锥接触](../output/StressTensor/Cone/Pairs.lean)提供。四颜色转换见[有限 Fourier 展开](../output/StressTensor/ParityBridge/Fourier.lean)。强版应力张量存在性仍须由其余链条合成。

## 证明

* [代数](../output/StressTensor/Separation/Collision.lean)把两组配对的十六项重排成两个四项和。群元用 `Fin 4`，运算为异或。单位元为 $0$，$1$ 翻第零坐标，$2$ 翻第一坐标。实际碰撞展开见 [Orbit](../output/StressTensor/Separation/Orbit.lean)，从[三点球壳配对](../output/StressTensor/Shear/Matrix/Triple.lean)和[成对态旋转伸缩](../output/StressTensor/RadialAnalytic/Component.lean)导出。物理位移取 $tr$ 时，真空系数保留 $\lVert m\rVert^2 t^{-2\Delta}$。
* [角频界](../output/StressTensor/Separation/Spectrum.lean)使用初级态一级 Gram 矩阵的[严格角动量界](../output/StressTensor/Unitarity/Main.lean)及[有限维角频表示](../output/StressTensor/Unitarity/Finite/Fourier.lean)。逐层取初级态和低一层后裔的张成，得到每个正能级 $q$ 的所有角频均满足 $|k|<q$。一张反射后的二维平面足以经过任意给定方向。
* [谱余项](../output/StressTensor/Separation/Projection.lean)按任意固定阶数 $n$ 截断。[径向系数](../output/StressTensor/Separation/RadialCoefficient.lean)在模掉 $o(r^n)$ 的商空间上提取 $r^n$ 的系数。[角向系数交换](../output/StressTensor/Separation/Exchange.lean)只用有限频段。[首次碰撞](../output/StressTensor/Separation/Diagonal.lean)中，能量 $q$ 与 Taylor 阶 $j$ 满足 $q+j=n$ 时，最高频 $n$ 只能来自真空。
* [二次碰撞](../output/StressTensor/Separation/OffDiagonal.lean)先固定 $n$，再取任意 $m>n$ 阶角向微分。远端微分带因子 $r^m$，不贡献第 $n$ 阶。[平面极坐标单项式](../output/StressTensor/Separation/PowerJet.lean)产生广义二项式系数 $\binom{(q+k)/2-\Delta}{m}$，真空项为 $\binom{-\Delta}{m}$。[有限消去](../output/StressTensor/Separation/Elimination.lean)用算子 $u_m\mapsto(m+1)u_{m+1}+mu_m$ 分别消去各正能通道。严格角频界保证这些特征值都与真空不同。
* [解析延拓](../output/StressTensor/Separation/Continuation.lean)从所有方向上的零系数推到删去有限点后的整个空间。[任意组数归纳](../output/StressTensor/Separation/Induction.lean)保留额外同位配对，用[单位元碰撞](../output/StressTensor/Cone/Fusion.lean)补齐最后一种配对。[实际入口](../output/StressTensor/Separation/Main.lean)消去内部局部展开、延拓及碰撞假设。

## 核查

在本单元 `output/` 下使用共享入口 `./check StressTensor/Separation/Verify.lean`。本分支全部 41 个模块已逐文件通过。入口及另外五条关键声明的公理依赖均为 `propext`、`Classical.choice`、`Quot.sound`。本次只作 Lean 增量核查，未运行 Comparator。
