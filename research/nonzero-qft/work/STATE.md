# 三维 Ising 标度极限的形式化状态

命题 A、命题 B 和非高斯边缘分布辅助命题均已在 Lean 中无条件证明。命题 B 的独立入口是 [NonGaussianQFT.Challenge](../output/NonGaussianQFT/Challenge.lean)，核验情况与依赖见 [NONGAUSSIAN.md](NONGAUSSIAN.md)。以下记录命题 A。

## 命题 A

本单元使用题面提交 `3cb1ac6f220125060ea5463d13f57245c1469758`。解答为 `NonzeroQFT.Challenge` 中的同名无条件定理。原题中的临界自由 Gibbs 态和非零标量 OS 切向场均由证明构造。陈述、格点估计的证明、移植来源与核验命令见[交付说明](../output/README.md)。[来源记录](../input/SOURCE.md)保留了固定版本的题面、证据和相关 Lean 仓库调研。

## 核验结果

2026-11-30，在新临时目录中从提交 `6bf8358` 导出完整的 `output/`，复用固定版本 mathlib 的共享缓存，并由 Lake 重新取得题面、编译本项目源码。原题 Comparator 按 macOS 流程以 `--inadvisably-no-sandbox` 运行；题面声明匹配，默认 Lean 内核接受导出的证明，进程退出码为 0。同一目录的完整 `lake build` 成功（19,553 项任务），通过包入口 `import NonzeroQFT` 复核了声明和公理依赖。

Lean 已检查无参数声明 `ConstructiveQFT.Model.Ising3D.ScalingLimit.exists_nonzero_qft_limit`。对完整证明运行 `#print axioms` 得到 `propext`、`Classical.choice`、`Quot.sound`。[主定理](../output/NonzeroQFT/Challenge.lean) · [固定的 Comparator 配置](../output/comparator.json)

## 已证明

* [GriffithsBox](../output/NonzeroQFT/GriffithsBox.lean)与[FreeState](../output/NonzeroQFT/FreeState.lean)从自由有限盒的权重证明 Griffiths 不等式、热力学极限存在唯一及弱收敛。与单自旋翻转、关联函数的几何对称性结合，得到格点场的中心性、关联非负和平移不变性。
* [Magnetization](../output/NonzeroQFT/Magnetization.lean)证明每个正网格上的自旋 Dirac 级数在强对偶上一致收敛；格点场关于自旋配置连续。[ReflectionBox](../output/NonzeroQFT/ReflectionBox.lean)用时间零层分解，证明有限自由盒的反射正性并传递到极限态。
* [HermiteCompactness](../output/NonzeroQFT/HermiteCompactness.lean)给出无条件的子列紧性，适用于固定探针和任意严格递增正整数半径序列。证明依次使用平移分块的统一方差半范数界、三维 Hermite 展开、紧能量次水平集和 Prokhorov 定理。可在易感率的两个尺度比例都得到控制后再使用紧性。
* [SelectionSusceptibility](../output/NonzeroQFT/SelectionSusceptibility.lean)从盒平均界与气泡和发散推出选择所需的超线性易感率增长。[Selection](../output/NonzeroQFT/Selection.lean)给出一个固定正时间测试函数的严格正的极限反射矩。格点方差只在单一紧支撑探针上定标。[ProbeLimit](../output/NonzeroQFT/ProbeLimit.lean)构造原题中的正场单位。
* [WickGrowth](../output/NonzeroQFT/WickGrowth.lean)从有限盒自旋 Wick 不等式推出同一子列上的全部混合矩收敛和联合 OS II 增长控制。[OSLattice](../output/NonzeroQFT/OSLattice.lean)构造联合矩分布并验证 OS 公理。

## 旋转证明

* [SpectralJumpPacketCone](../output/NonzeroQFT/SpectralJumpPacketCone.lean)证明实际正时间多项式的联合谱满足两个坐标谱锥不等式。证明依次使用原生反射 Hankel 正性、矩阵谱表示、Yukawa 壳纤维、联合 Fourier 楔形域与对角圆盘上的 Stieltjes 跳跃。[TranslationOperator](../output/NonzeroQFT/TranslationOperator.lean)实现了同一 OS Hilbert 空间上的全纯收缩平移算子。
* [RegularitySeparated](../output/NonzeroQFT/RegularitySeparated.lean)从有统一界的原生法向严格切口延拓出发，证明各阶实际矩在所有互异构形上具有实解析代表，且沿全部光滑化半径趋零时逐点收敛。[TwoPointTubeRotation](../output/NonzeroQFT/TwoPointTubeRotation.lean)证明任意互异点对在每个坐标平面的所有角度下旋转不变。
* [InsertionActual](../output/NonzeroQFT/InsertionActual.lean)使用所选网格上的协方差衰减、真实场的 Wick 界和有序插入链构造自伴点插入。其在分离实点簇上的谱截止尾界对间距、中心位置及光滑化一致。[OrderedProductActual](../output/NonzeroQFT/OrderedProductActual.lean)在完整有序复管域中构造 Hilbert 值簇向量；实轴上的值是原来的点簇。
* [AngularMiddleActual](../output/NonzeroQFT/AngularMiddleActual.lean)从低一偶数阶的逐点旋转不变性控制两个端点的范数，接入三个复平移和两个中间谱截止的真实矩阵元，证明手稿 (A50) 的增长界。[AngularInduction](../output/NonzeroQFT/AngularInduction.lean)完成阶数归纳。[AngularAELimit](../output/NonzeroQFT/AngularAELimit.lean)利用四分之一转周期得到每个固定旋转的几乎处处不变性。[ContactMeasure](../output/NonzeroQFT/ContactMeasure.lean)与[ContactRotation](../output/NonzeroQFT/ContactRotation.lean)将结论推广到碰撞集在内的完整分布。整条角向证明已接入命题 A。

## 同时控制短距和长距的尺度

[BalancedLimit](../output/NonzeroQFT/BalancedLimit.lean)已证明，对给定临界自由态，若盒易感率在大半径至少线性增长，并在所有正整数半径至多二次增长，则该态有题面要求的非零 QFT 切向场。

* 在整数半径上同时选取两种比例。已选半径 $N$ 对所有较小尺度满足 $χ(r)/χ(N)≤\sqrt{r/N}$，对所有较大尺度满足 $χ(r)/r^2≤2χ(N)/N^2$。研究小尺度时使用 $χ(r)^2/r$ 的历史最大值，研究大尺度时使用尾部 $χ(r)/r^2$ 的近似上确界。[选尺度](../output/NonzeroQFT/BalancedScale.lean)
* 前一个界使半径减半后的盒至多承载四分之三的质量，并使碰撞邻域中的质量趋零。后一个界在所选网格上给出大距离的逆距离估计。抽取强对偶上的收敛子列后，选择性质仍成立，足以验证聚类、实点插入链的谱尾和全部阶旋转。[共同子列](../output/NonzeroQFT/BalancedContact.lean) · [大距离估计](../output/NonzeroQFT/BalancedInfrared.lean) · [旋转](../output/NonzeroQFT/BalancedRotation.lean)
* 线性下界对每个整数半径有具体常数 $χ(n)≥n/6$。有限图上的高温展开、切面换色和幽灵自旋图给出有限盒 Simon 不等式；将不同边界位置的磁化用中心小盒磁化控制，再由有限图权重连续性达到正磁化阈值。[切面换色](../output/NonzeroQFT/BalancedLowerSimonSwitch.lean) · [临界下界](../output/NonzeroQFT/BalancedLowerActual.lean)
* 对上界，将自由盒嵌入周期格。固定立方盒外所有自旋，条件磁化的绝对值小于等于同一盒的正边界磁化。因此，次临界格点的周期零模在热力学极限中消失。周期格 Gaussian domination 和有限块 Fourier 估计给出 $χ(n)≤Cn^2$；在单点块上使用同一估计还给出一个确有正磁化的低温状态。[周期边界](../output/NonzeroQFT/TorusBoxConditional.lean) · [次临界零模](../output/NonzeroQFT/TorusSubcriticalZero.lean) · [有限温度的有序相](../output/NonzeroQFT/TorusLowTemperatureActual.lean) · [临界上界](../output/NonzeroQFT/AtlasUpperCube.lean)
* 有限 Fourier 部分取自固定提交的 Atlas，在本工程的 Lean 和 mathlib 上移植了所需声明。有限盒权重、自由无限体积态及两套正磁化临界点的定义也已直接比较。[移植来源](../output/vendor/atlas/ORIGIN) · [自由态](../output/NonzeroQFT/AtlasFreeState.lean) · [临界点](../output/NonzeroQFT/AtlasCritical.lean)

## 保留的替代证明

工程保留从临界气泡和发散及跨尺度红外界出发的条件定理 `exists_nonzero_qft_limit_of_bubble_and_slidingInfrared`。原题的无条件证明使用上述单尺度双边界。更强的全距离逐点估计的 Atlas 适配草稿与重建脚本存于 [draft/atlas-port](../draft/atlas-port/README)；该可选移植尚有上游模块待核验。[已发表估计及其作用](../output/README.md) · [点态估计草稿](../draft/AtlasFreeEndpoint.lean)
