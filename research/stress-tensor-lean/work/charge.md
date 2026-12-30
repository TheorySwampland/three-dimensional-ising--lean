# 局部 Ward 定标

[主入口](../output/StressTensor/Charge/Main.lean)证明 [v5 (15)](https://github.com/ACACIA0047/research-release/blob/main/manuscript/three-dimensional-ising/stress-tensor/v5/en/paper.tex#L2520-L2555) 的应力磁磁三点系数。[题面](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/QFTModel/Ising3D/QuantumFieldTheory/StressTensor/Definition.lean)中这一项可以直接用 `StressTensor.Charge.of_primary h hl hw ha hs hp`。六个参数依次为原题磁场见证、`HasSmearedLimit`、`HasWardIdentity`、`AgreesAtSeparation`、`HasSeparatedLimit`、`IsPrimary`。没有应力谱或额外幂速条件。这里仍需证明这些输入在所求的同一插入上成立。

若已有 [ThreePoint.HasThreePoint](../output/StressTensor/ThreePoint/Basic.lean) 给出的未知系数 $c$，用 `Charge.coefficient_of_pair` 可只依赖磁二点的分离核表示与单位归一化、单次插入格点极限、Ward 恒等式、分离相容性和这条三点形状，得 $c=-3\Delta/(8\pi)$。

## 论证

* [窗口构造](../output/StressTensor/Charge/Window.lean)同时缩小三个尺度。令 $e=(1,0,0)$，取截断局部伸缩 $v(z)=z\chi(|z/t|^2)$，磁窗分别为 $f(x/t^2)$ 与 $f((y-e)/t^2)$，其中 $f$ 光滑紧支且积分为一。第二个磁窗的 Ward 响应为零，第一个在缩放后为 $F(x)=-\operatorname{div}(xf)+\Delta f$，积分等于 $\Delta$。
* [格点恒等式](../output/StressTensor/Charge/Response.lean)可从应变扣去 $\chi I$，无需预设裸函数 `smeared` 线性。剩下的矩阵在 $z=tu$ 为 $2\chi'(|u|^2)uu^\top$。[支撑分离](../output/StressTensor/Charge/Support.lean)证明其闭支撑远离两个磁窗，此时可用同一插入的[分离公式](../output/StressTensor/Charge/Insertion.lean)。
* [换元与紧集控制](../output/StressTensor/Charge/Integral.lean)对两边使用完全相同的磁窗体积因子。应力变量贡献 $t^3$，恰好消去三点核在第一磁点附近的奇异性。[剖面延拓](../output/StressTensor/Charge/Shape.lean)和[球坐标积分](../output/StressTensor/Charge/Polar.lean)给出[两侧极限](../output/StressTensor/Charge/Limit.lean)，分别为 $c\,(2/3)(-4\pi)$ 和 $\Delta$。

## 核验

从 `output/` 经 `./check StressTensor/Charge/<name>.lean` 逐个检查。上游使用同一单元的 `ThreePoint.Basic`、`ThreePoint.Weight`、`ThreePoint.Main`、`Ward.Test`、`Template`、`Sampling` 和 `Trace`，以及已有的 `UniqueCFT` 引理。单元内的检查顺序如下。

1. `Basic`、`Integral`、`Support`、`Polar`。
2. `Shape/Algebra`、`Shape`。另一路为 `Window/Bump`、`Window/Flux`、`Window/Strain`、`Window/Test`、`Window`。
3. `Limit`、`Response`、`Insertion`、`Main`、[Verify](../output/StressTensor/Charge/Verify.lean)。

严格单文件检查已过。四个入口 `coefficient_of_pair`、`coefficient`、`normalized`、`of_primary` 的公理依赖均为 `propext`、`Classical.choice`、`Quot.sound`。

## 接续入口

同一分工下的后续结果分别记录在以下目录。每个目录的 `Verify.lean` 只检查列出的分支入口。汇总计入共同完成的相依引理。

* [径向酉界与球壳二点式](../output/StressTensor/Unitarity/README.md)给双镜剪切能量下界、等号时张量及其后裔散度，以及两组响应的任意对称无迹极化配对。对同一响应，二点系数为 $2\lVert P.W(\mathrm{face})\rVert^2$。需要由构造端给出非零响应。
* [高斯四阶估计](../output/StressTensor/Affine/Chaos/README.md)给任意有号有限混合和两混合之差的四阶矩上界，导数极限使用同一估计。
* [径向解析性](../output/StressTensor/RadialAnalytic/README.md)给半群、单磁点、双磁记录的实解析性，另含分层旋转伸缩、单位磁态非零和二点范数定标。
* [Taylor 余项](../output/StressTensor/Ward/Remainder/README.md)的 `eventually_vanishes h hf hv` 已接入原始局部性结果。任意紧支速度与磁窗族均可取充分大的观测盒。两项分别保留二次速度及其增益和更高余项。

五个目录的审计入口数依次为 `Charge` 四项、`Unitarity` 二十四项、`Affine/Chaos` 四项、`RadialAnalytic` 二十项、`Ward/Remainder` 十四项，共六十六项。审计范围限各自的 Lean 声明及其依赖，不含完整强版实现的独立核验。
