# 中心化磁对、剪切检出和网格耦合

本分支承接 [v2](../input/README.md) 的强版存在性证明。下述结论的前提均保留在 Lean 声明中。原格测量式 (C) 单列于 [主状态](STATE.md)。

## 中心化磁对

[PrimaryShift.Main](../output/StressTensor/PrimaryShift/Main.lean) 的 `centered_bound` 对任意有限组分离外端、任意极化和充分小的正半径，给出所有单位方向共用的上界

$$
\left|(2r)^{2\Delta}K_{k,m+2}(x;re,-re,y;A)-K_{k,m}(x;y;A)\right|\le C r^{2\Delta}.
$$

输入为磁场见证、实际混合核的 `HasSeparatedLimit` 和应力壳的 `Contact.PredictionBound`。[Pair](../output/StressTensor/PrimaryShift/Pair.lean) 在原格上把两自旋分别投至互离小壳，利用偶性和外部相对密度控制其与任意外端读数的协方差。[Exterior](../output/StressTensor/PrimaryShift/Exterior.lean) 控制混合外腿乘积，[Connected](../output/StressTensor/PrimaryShift/Connected.lean) 传至实际分离核。严格维数下界 $2\Delta>1$ 即得 `PrimaryShift.small`，供 [初级性](primary.md) 使用。

## 剪切检出

[Shear.Detect.Native](../output/StressTensor/Shear/Detect/Native.lean) 的 `native` 从 `Native.Response`、`PairTest`、`PairFrame` 和 `Lower.Reads` 同时得到原生剪切非零和斜向磁对差的三阶投影非零。三次 Householder 反射和半径换算先给出 `native_orbit`。局部分离 Ward 读数选出非零外部磁窗。Kelvin 反演将其送入球内，[Partition](../output/StressTensor/Shear/Detect/Partition.lean) 使用递归光滑截断保持非负性，[Extract](../output/StressTensor/Shear/Detect/Extract.lean) 选出趋向两个相异点的概率探针。若斜向差投影消失，两次反射加公共垂线就使三阶读数与方向无关，双镜奇性使其对剪切为零。由初级态的无穷远配对可切换至这两点的中点球，和上述检出矛盾。未使用应力三点函数、未知系数的符号或已知应力非零。后续见 [剪切融合](shear.md)。

## 网格耦合

* [Grid.Lift](../output/StressTensor/Local/Grid/Lift.lean) 的 `siteLift s L` 把半径 $sL$ 的有限格点向量等距嵌入物理 Lebesgue $L^2$，按边长 $1/s$ 的普通半开格胞取值。索引零处用单位格胞使定义全域化，极限证明只用最终正的宽度。
* [Grid.Main](../output/StressTensor/Local/Grid/Main.lean) 和 [Grid.Along](../output/StressTensor/Local/Grid/Along.lean) 的 `tendsto_full`、`tendsto_masked`、`tendsto_masked_along` 在共同高斯编码上证明普通或带掩膜的密度平方差积分趋零。宽度是任意两列趋于无穷的自然数，允许空间维数变化。掩膜只需在几乎每个物理点最终稳定于同一集合。使用原格 $\sqrt{s^3}\,\mathrm{amplitude}(\nu,s)/z(1/s)\to1$，以及 `UniqueCFT.Sampling` 的逐点极限、Wick 上界和平方误差控制。由 `UniqueCFT.Probe.integral_distance_sq` 转换每阶张量，再用放大二阶矩控制高阶项。[Upper](../output/StressTensor/Local/Grid/Upper.lean) 另给任意实阶 $\beta\ge1$ 的正反矩界。
* [Double.Cauchy](../output/StressTensor/Local/Grid/Double/Cauchy.lean) 的 `p_cauchy`、`q_cauchy` 适用于共同自旋的两份高斯报告。每个物理点附加一个公平二值标记实现两份正交读数，忘掉标记保持配置测度。可见掩膜和实际域分别满足 `StableAlong`。
* [Grid.Rigid](../output/StressTensor/Local/Grid/Rigid.lean) 的 `lim_rotated`、`tendsto_rotated` 允许两套不同的正交坐标和固定中心，要求两份掩膜在同一物理点最终作相同决定。[Identity](../output/StressTensor/Local/Grid/Rigid/Identity.lean) 提供固定一侧为标准坐标的化简、从稳定掩膜构造 `Matching` 以及标准共同高斯空间上的 `lim_read`。

## 同一外部报告

[Coupling.Basic](../output/StressTensor/Affine/Locality/Coupling/Basic.lean) 逐站取两份掩膜实际强度之大者。附加一份独立高斯噪声后，正交变换给出两个正确的外部边际，强度与掩膜相等的站点逐样本相等。[Law](../output/StressTensor/Affine/Locality/Coupling/Law.lean) 的 `joint_preserving` 由同一自旋和三份高斯噪声实现条件内报告。[Mean](../output/StressTensor/Affine/Locality/Coupling/Mean.lean) 的 `mean` 逐自旋应用 Jensen，将联合分数差的二次范数转回原格平均分数差。[Single](../output/StressTensor/Affine/Locality/Coupling/Single.lean) 补充单个分数的保留噪声和平均噪声两项传递。

## 检查

2026-12-17 04:02 UTC，在本单元 `output/` 通过共享增量入口逐文件检查四个目录共 49 个模块。以下四个入口共核查 32 条声明，均只用 `propext`、`Classical.choice`、`Quot.sound`。

```sh
./check StressTensor/PrimaryShift/Verify.lean
./check StressTensor/Shear/Detect/Verify.lean
./check StressTensor/Local/Grid/Verify.lean
./check StressTensor/Affine/Locality/Coupling/Verify.lean
```

尚须由主端合并其余分支，给出强版所需的原生响应、分离 Ward、微观定标与壳控制等上游。本分支未运行正式 Comparator 或独立内核重放。
