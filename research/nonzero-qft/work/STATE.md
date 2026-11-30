# 命题 A 的形式化状态

本单元使用题面提交 `3cb1ac6f220125060ea5463d13f57245c1469758`。解答为 `NonzeroQFT.Challenge` 中的同名条件定理。陈述、显式假设及出处、证明结构与核验命令见[交付说明](../output/README.md)。[来源记录](../input/SOURCE.md)保留了固定版本的题面、证据和相关 Lean 仓库调研。

## 核验结果

* 已从受版本控制的 `output/` 在独立临时目录恢复工程。用锁定版本的题面和共享 mathlib 运行 `lake build`，全部正式模块构建通过。对主定理运行 `#print axioms` 得到 `propext`、`Classical.choice`、`Quot.sound`。科学假设都是声明的参数。
* 已用固定提交的脚本生成并保存[Comparator 配置](../output/comparator.json)。原题 Comparator 对带显式前提的声明报告 `Challenge and solution theorem statement do not match`。无条件 A 的验收尚未通过。

## 已证明

* [GriffithsBox](../output/NonzeroQFT/GriffithsBox.lean)与[FreeState](../output/NonzeroQFT/FreeState.lean)从自由有限盒的权重证明 Griffiths 不等式、热力学极限存在唯一及弱收敛。与单自旋翻转、关联函数的几何对称性结合，得到格点场的中心性、关联非负和平移不变性。
* [Magnetization](../output/NonzeroQFT/Magnetization.lean)证明每个正网格上的自旋 Dirac 级数在强对偶上一致收敛；格点场关于自旋配置连续。[ReflectionBox](../output/NonzeroQFT/ReflectionBox.lean)用时间零层分解，证明有限自由盒的反射正性并传递到极限态。
* [HermiteCompactness](../output/NonzeroQFT/HermiteCompactness.lean)给出无条件的子列紧性，适用于固定探针和任意严格递增正整数半径序列。证明依次使用平移分块的统一方差半范数界、三维 Hermite 展开、紧能量次水平集和 Prokhorov 定理。这一范围足以容纳所选的易感率创纪录尺度。
* [SelectionSusceptibility](../output/NonzeroQFT/SelectionSusceptibility.lean)从盒平均界与气泡和发散推出选择所需的超线性易感率增长。[Selection](../output/NonzeroQFT/Selection.lean)给出一个固定正时间测试函数的严格正的极限反射矩。格点方差只在单一紧支撑探针上定标。[ProbeLimit](../output/NonzeroQFT/ProbeLimit.lean)构造原题中的正场单位。
* [WickGrowth](../output/NonzeroQFT/WickGrowth.lean)从有限盒自旋 Wick 不等式推出同一子列上的全部混合矩收敛和联合 OS II 增长控制。[OSLattice](../output/NonzeroQFT/OSLattice.lean)构造联合矩分布并验证 OS 公理。

## 旋转证明

* [SpectralJumpPacketCone](../output/NonzeroQFT/SpectralJumpPacketCone.lean)证明实际正时间多项式的联合谱满足两个坐标谱锥不等式。证明依次使用原生反射 Hankel 正性、矩阵谱表示、Yukawa 壳纤维、联合 Fourier 楔形域与对角圆盘上的 Stieltjes 跳跃。[TranslationOperator](../output/NonzeroQFT/TranslationOperator.lean)实现了同一 OS Hilbert 空间上的全纯收缩平移算子。
* [RegularitySeparated](../output/NonzeroQFT/RegularitySeparated.lean)从有统一界的原生法向严格切口延拓出发，证明各阶实际矩在所有互异构形上具有实解析代表，且沿全部光滑化半径趋零时逐点收敛。[TwoPointTubeRotation](../output/NonzeroQFT/TwoPointTubeRotation.lean)证明任意互异点对在每个坐标平面的所有角度下旋转不变。
* [InsertionActual](../output/NonzeroQFT/InsertionActual.lean)由跨尺度红外界、真实场的 Wick 界和有序插入链构造自伴点插入。其在分离实点簇上的谱截止尾界对间距、中心位置及光滑化一致。[OrderedProductActual](../output/NonzeroQFT/OrderedProductActual.lean)在完整有序复管域中构造 Hilbert 值簇向量；实轴上的值是原来的点簇。
* [AngularMiddleActual](../output/NonzeroQFT/AngularMiddleActual.lean)从低一偶数阶的逐点旋转不变性控制两个端点的范数，接入三个复平移和两个中间谱截止的真实矩阵元，证明手稿 (A50) 的增长界。[AngularInduction](../output/NonzeroQFT/AngularInduction.lean)完成阶数归纳。[AngularAELimit](../output/NonzeroQFT/AngularAELimit.lean)利用四分之一转周期得到每个固定旋转的几乎处处不变性。[ContactMeasure](../output/NonzeroQFT/ContactMeasure.lean)与[ContactRotation](../output/NonzeroQFT/ContactRotation.lean)将结论推广到碰撞集在内的完整分布。整条角向证明已接入命题 A。

## 仅需单尺度估计的另一条证明

[BalancedLimit](../output/NonzeroQFT/BalancedLimit.lean)已证明，对给定临界自由态，若盒易感率在大半径至少线性增长，并在所有正整数半径至多二次增长，则该态有题面要求的非零 QFT 切向场。

* 在整数半径上同时选取两种比例。已选半径 $N$ 对所有较小尺度满足 $χ(r)/χ(N)≤\sqrt{r/N}$，对所有较大尺度满足 $χ(r)/r^2≤2χ(N)/N^2$。研究小尺度时使用 $χ(r)^2/r$ 的历史最大值，研究大尺度时使用尾部 $χ(r)/r^2$ 的近似上确界。[选尺度](../output/NonzeroQFT/BalancedScale.lean)
* 前一个界使半径减半后的盒至多承载四分之三的质量，并使碰撞邻域中的质量趋零。后一个界在所选网格上给出大距离的逆距离估计。抽取强对偶上的收敛子列后，选择性质仍成立，足以验证聚类、实点插入链的谱尾和全部阶旋转。[共同子列](../output/NonzeroQFT/BalancedContact.lean) · [大距离估计](../output/NonzeroQFT/BalancedInfrared.lean) · [旋转](../output/NonzeroQFT/BalancedRotation.lean)
* 当前三维模型若满足 $c/r^2≤G(x)≤C/r$（$r$ 为非零位移的最大坐标绝对值），在立方壳上求和就得到所需两个单尺度界。Atlas 的 `StatMech.FrontierA.criticalIsingTwoPoint_powerBounds` 已给出该形式的估计。应用于本工程需在固定工具链上编译其依赖，并识别有限盒 Gibbs 权重、自由态二点极限及正边界临界温度。[单尺度结论](../output/NonzeroQFT/BalancedSusceptibility.lean) · [Atlas 源码](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/Atlas/StatisticalMechanics/Code/FrontierA/IsingCriticalPowerBounds.lean)

## 尚待形式化的格点输入

主定理只保留临界气泡和发散与跨尺度红外界这两个已发表输入。二者的精确量词、文献及题面临界点约定见[交付说明](../output/README.md)。

* [PublishedBubble](../output/NonzeroQFT/PublishedBubble.lean)已从任意大距离上的轴向下界 `PublishedCriticalAxialLowerBound` 推出气泡和发散。下一步可从 Duminil-Copin–Panis 的反射随机流不等式 (1.12) 和临界锐性长度估计建立所需 (1.13)。当前格点流展开与切换引理在[CurrentSwitching](../output/NonzeroQFT/CurrentSwitching.lean)。[定理 1.2–1.3](https://arxiv.org/html/2404.05700v2#S1.ThmThm3)
* [PublishedInfrared](../output/NonzeroQFT/PublishedInfrared.lean)建立了次临界到临界的传递。待证的是对统一常数 $C$ 和 $0<\beta<\beta_c$ 的滑动尺度估计，所用自由盒易感率已在该模块固定。[定理 5.6](https://arxiv.org/html/1912.07973v4#S5.Thmtheorem6)
* 题面固定了正边界自发磁化的临界点。引用以易感率定义临界点的结果时，需以同一零外场最近邻 Ising 模型识别两个阈值。[题面](https://github.com/ACACIA0047/constructive-qft-comparator/tree/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Foundation) · [Aizenman–Barsky–Fernández](https://webspace.science.uu.nl/~ferna107/papers/_87_ABF_JSP.pdf#page=3)
