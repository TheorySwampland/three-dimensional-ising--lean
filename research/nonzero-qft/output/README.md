# 三维 Ising 模型的标度极限

本工程证明命题 A、命题 B 和非高斯边缘分布辅助命题。两个库使用同一个固定版本的题面。本文介绍 A，另见 [B 的定理、证明和核验方法](NONGAUSSIAN.md)及[增量构建说明](SETUP.md)。

## 命题 A

Lean 工程给出命题 A 的无条件证明。主定理使用固定提交的题面定义，包括临界自由 Gibbs 态、强 Schwartz 对偶上的场律及 OS 公理。[解答](NonzeroQFT/Challenge.lean) · [原题](https://github.com/ACACIA0047/constructive-qft--comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Challenge.lean#L11-L15)

## 陈述

存在一个临界自由边界 Gibbs 态、一列趋于零的正网格和正的确定性场单位，使得重标度的格点磁化场在强对偶上依律收敛到场律 μ。对同一子列，每组实 Schwartz 测试函数的混合矩都收敛。极限场居中，联合矩分布欧氏不变，其在碰撞对角线处平坦的测试函数上的限制满足标量 OS 公理与 OS II 增长界。某个支撑在正时间半空间的紧支撑实测试函数具有严格正的反射二点矩。[题面数学表述](https://github.com/ACACIA0047/constructive-qft--comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/problem/ising-3d/scaling-limit/statement.md#a-nonzero-qft)

```lean
theorem ConstructiveQFT.Model.Ising3D.ScalingLimit.exists_nonzero_qft_limit :
    ∃ (ν : CriticalState) (μ : FieldLaw), IsQFTTangent ν μ
```

## 格点估计

写 $G(x)$ 为临界自由态的二点关联，$χ(r)$ 为 $G$ 在半径 $r$ 的格点立方体上的和。Lean 对每个临界自由态证明 $r/6≤χ(r)≤Cr^2$，其中 $C>0$，$r$ 为正整数。两侧使用题面规定的同一铁磁最近邻模型和正边界自发磁化临界点。

* **周期格与正边界。** 固定立方盒外的全部自旋得到题面的外边界 Gibbs 权重。任意固定边界下内点磁化的绝对值受全正边界磁化控制，因此较远的周期格点对也有此上界。在临界点以下，正边界原点磁化沿全部盒半径趋零，归一化零 Fourier 模随周期趋大而消失。反过来，对单点应用周期格红外估计，可在充分大的逆温度下给出严格正的磁化极限。[边界比较](NonzeroQFT/TorusBoundaryComparison.lean) · [条件概率](NonzeroQFT/TorusBoxConditional.lean) · [次临界零模](NonzeroQFT/TorusSubcriticalZero.lean) · [有序相](NonzeroQFT/TorusLowTemperatureActual.lean)
* **二次上界。** 将嵌入周期格的自由盒补全铁磁键，Griffiths 不等式使每个自旋对期望单调增加。周期格 Gaussian domination 给出块平均协方差的 Fourier 上界。在非零频率上应用定量格林函数界，在零频率上取次临界大体积极限，再从下方逼近临界逆温度。把盒中位移按出现次数相加，得到 $χ(r)≤Cr^2$。[有限盒比较](NonzeroQFT/TorusBoxFreePair.lean) · [移植的 Fourier 估计](vendor/atlas/ORIGIN) · [临界上界](NonzeroQFT/AtlasUpperCube.lean)
* **线性下界。** 在高温图展开的两份边集中，沿内源通往切面的路径交换边，移除一条穿越切面的边。由其标签可恢复原边集。权重损失给出 $\tanh β$，归一化得有限 Simon 不等式。把全正外边界写成一个幽灵自旋，比较两个嵌套盒的正磁化。有限图权重关于 $β$ 连续，将下界传到出现正磁化的温度集合的下确界。在不交的立方壳上求和，得到 $χ(r)≥r/6$。[切面不等式](NonzeroQFT/BalancedLowerSimonSwitch.lean) · [有限盒收缩](NonzeroQFT/BalancedLowerSimonPlus.lean) · [临界下界](NonzeroQFT/BalancedLowerActual.lean)

## 连续极限

* 将盒 Gibbs 权重写成自旋乘积的指数，证明有限铁磁图上的 Griffiths 不等式。盒自旋矩随体积单调，有限柱集由自旋乘积展开，因此自由盒测度有唯一热力学极限。固定时间零层后，两半盒的权重分解，反射型成为半盒期望的模方。反射正性通过自由盒弱极限传递给格点场。[GriffithsBox](NonzeroQFT/GriffithsBox.lean) · [FreeState](NonzeroQFT/FreeState.lean) · [ReflectionBox](NonzeroQFT/ReflectionBox.lean)
* 固定一个在原点附近等于一的光滑探针，用其二阶矩的平方根给磁化场定标。平移探针平台上的小盒，再对格点求和，得到对所有整数倒数网格一致的 Schwartz 半范数二阶矩界。三维 Hermite 展开把场律实现为可分度量空间上的概率测度，经带紧次水平集的能量控制与 Prokhorov 定理抽出在强对偶上依律收敛的子列。[SelectionBlockSum](NonzeroQFT/SelectionBlockSum.lean) · [HermiteCompactness](NonzeroQFT/HermiteCompactness.lean)
* 用上述双边界选出任意大的半径 $N$，使所有 $1≤r≤N$ 满足 $χ(r)/χ(N)≤\sqrt{r/N}$，同时使所有 $r≥N$ 满足 $χ(r)/r^2≤2χ(N)/N^2$。立方对称性迫使有正比例的二点关联质量位于一侧远离反射平面的壳层。一个固定测试函数在这些尺度上有一致的正反射矩下界。再从这些尺度抽取紧子列。Wick 上界控制所有阶的混合矩，因而该固定测试的正下界传递到同一极限场。自由盒自旋翻转给出居中性。[尺度选择](NonzeroQFT/BalancedScale.lean) · [正的反射矩](NonzeroQFT/BalancedContact.lean) · [WickGrowth](NonzeroQFT/WickGrowth.lean) · [Center](NonzeroQFT/Center.lean)
* 用加权关联界在联合 Schwartz 测试空间构造连续线性泛函，并识别其在乘积测试上的值。构造可用细于所选子列尾滤子的超滤子。场律及全部混合矩本身均沿原子列收敛。格点场的反射正性、置换对称性与其余解析估计给出题面指定的 OS 族。[OSLattice](NonzeroQFT/OSLattice.lean) · [ProbeLimit](NonzeroQFT/ProbeLimit.lean)

* 双自旋展开把每条键化为有限个有标记的边副本。固定总流后，沿连接源点的路径交换颜色，得到配对递推及有限盒 Wick 上界，允许重复插入。固定镜面自旋后的 FKG 比较给出易感率所需的盒平均界。聚类由有限自旋正相关、截断、跨盒协方差的衰减与矩界推出。[CurrentStep](NonzeroQFT/CurrentStep.lean) · [SelectionSusceptibility](NonzeroQFT/SelectionSusceptibility.lean) · [OSInfrared](NonzeroQFT/OSInfrared.lean)
* 在上述选定的尺度上，对每个正阶矩，紧集内靠近任意一条碰撞对角线的质量随邻域缩小而一致趋于零。因此分离点上的旋转恒等式决定完整分布的旋转恒等式。自旋翻转已使奇数阶矩消失。对于偶数阶，格点四分之一转的周期性与下面的整函数增长界共同推出角轨道为常数。[碰撞集质量](NonzeroQFT/BalancedContact.lean) · [ContactRotation](NonzeroQFT/ContactRotation.lean) · [Angular](NonzeroQFT/Angular.lean)

## 假设与公理

主定理没有显式假设。气泡和发散与跨尺度红外界还给出另一条充分条件，保存在 `exists_nonzero_qft_limit_of_bubble_and_slidingInfrared`。其文献来源分别是 Duminil-Copin–Panis 定理 1.8 与 Aizenman–Duminil-Copin 定理 5.6。无条件证明使用上面的格点估计和共同选尺度定理。[共同选尺度结论](NonzeroQFT/BalancedLimit.lean) · [定理 1.8](https://arxiv.org/html/2404.05700v2#S1.ThmThm8) · [定理 5.6](https://arxiv.org/html/1912.07973v4#S5.Thmtheorem6)

## 全部阶的旋转

1. 对紧支撑测试多项式的有限立方轨道，原生镜面反射正性给出正矩阵联合谱测度。将关联乘以 Yukawa 核后，横向 Fourier 变换由正壳卷积的能量纤维表示。两条对角轴上的全纯分支延拓到共同的复楔形域；对角截面包含一个完整圆盘。跨虚轴的两侧取同一解析值，从而排除低于横向动量的谱质量。去掉正则化和时间延迟，得到 $H\ge |P_1|,H\ge |P_2|$，并在同一多项式 OS 空间上构造前向复管域内的全纯收缩半群。[谱测度](NonzeroQFT/SpectralPacketNativeFrame.lean) · [Fourier 楔形域](NonzeroQFT/SpectralWedge.lean) · [实际场的谱锥](NonzeroQFT/SpectralJumpPacketCone.lean) · [平移半群](NonzeroQFT/TranslationOperator.lean)
2. 在任意两两互异的构形上，各阶光滑化矩沿全部正半径趋零时收敛到同一实解析密度。这一结论包括多个点在坐标轴上投影重合的构形。复旋转后的时间余量随虚角高度按 $e^{-|b|}$ 衰减，二点短距界的指数为三。结合立方对称的四分之一转周期，得到本题定标下的二点旋转不变性。[分离解析性](NonzeroQFT/RegularitySeparated.lean) · [二点旋转](NonzeroQFT/TwoPointTubeRotation.lean)
3. 对更高偶数阶，等间距插入链的 Wick 界给出自伴点插入 $A_t$ 的双指数谱尾。用有界谱截止构造有序的复点簇向量，并在实轴上识别为真实场的点簇。低一偶数阶的旋转不变性控制两个端点向量的范数。两个中间插入的截止误差经矩形估计传播到虚角高度 $b$，得到 $C_x(1+|b|)e^{3|b|}$。该界的指数型为三，首个非恒定四分之一转 Fourier 模式的指数型为四，故角轨道恒定。对点数归纳，再由碰撞集零质量推到完整的联合矩分布。[点插入](NonzeroQFT/InsertionActual.lean) · [有序簇向量](NonzeroQFT/OrderedProductActual.lean) · [高度估计](NonzeroQFT/AngularPhysicalBoundsHeight.lean) · [高阶归纳](NonzeroQFT/AngularMiddleActual.lean) · [旋转手稿](https://github.com/TheorySwampland/ising-model/blob/36e3c9e22d37d20ee714ba5ce6797b92056a3e5d/research/critical-3d-ising-conformal-limit-gpt-6-astra-pro-3.3.4/work/rotation-audit.md)

## 核验

从本目录运行以下命令。依赖恢复、版本和本地缓存用法见[构建说明](SETUP.md)。工程保留了移植源码的版本和许可。[Hermite 源码](vendor/gaussian-field/ORIGIN) · [Bochner 定理](vendor/bochner/ORIGIN) · [OSforGFF 的标量 Laplace 积分](NonzeroQFT/SpectralYukawaLaplace.lean) · [OSforGFF 许可证](vendor/osforgff/LICENSE) · [Hilbert6 谱演算](vendor/hilbert6/ORIGIN.md)

```sh
lake build
printf '%s\n' 'import NonzeroQFT' '#print axioms ConstructiveQFT.Model.Ising3D.ScalingLimit.exists_nonzero_qft_limit' | lake env lean --stdin
lake comparator --config comparator.json --inadvisably-no-sandbox
```

第三条命令使用题面指定的 macOS 核验方式。Linux 上可使用默认沙箱并省略最后一个选项。

命题 A 初次交付时，从版本控制源码恢复的独立工程通过完整 `lake build`（19,553 项任务）。已在同一目录运行固定版本 Comparator。默认 Lean 内核接受解答，最终判定为 `Your solution is okay!`。主定理的 `#print axioms` 实测结果为 `propext`、`Classical.choice`、`Quot.sound`。
