# 三维 Ising 模型的非零 QFT 子列

在临界气泡和发散与跨尺度红外界这两个已发表的格点估计下，Lean 证明了命题 A。工程给出条件定理 `ConstructiveQFT.Model.Ising3D.ScalingLimit.exists_nonzero_qft_limit`。结论、模型、强 Schwartz 对偶的拓扑和 OS 公理均直接使用固定提交的题面定义。主模块仅导入题面基础定义，不调用题面中留有占位符的挑战或辅助定理。[解答](NonzeroQFT/Challenge.lean) · [原题](https://github.com/ACACIA0047/constructive-qft-comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Challenge.lean#L11-L15)

## 陈述

存在一个临界自由边界 Gibbs 态、一列趋于零的正网格和正的确定性场单位，使得重标度的格点磁化场在强对偶上依律收敛到场律 μ。对同一子列，每组实 Schwartz 测试函数的混合矩都收敛。极限场居中，联合矩分布欧氏不变，其在碰撞对角线处平坦的测试函数上的限制满足标量 OS 公理与 OS II 增长界。某个支撑在正时间半空间的紧支撑实测试函数具有严格正的反射二点矩。[题面数学表述](https://github.com/ACACIA0047/constructive-qft-comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/problem/ising-3d/scaling-limit/statement.md#a-nonzero-qft)

## 证明

* 将盒 Gibbs 权重写成自旋乘积的指数，证明有限铁磁图上的 Griffiths 不等式。盒自旋矩随体积单调，有限柱集由自旋乘积展开，因此自由盒测度有唯一热力学极限。固定时间零层后，两半盒的权重分解，反射型成为半盒期望的模方。反射正性通过自由盒弱极限传递给格点场。[GriffithsBox](NonzeroQFT/GriffithsBox.lean) · [FreeState](NonzeroQFT/FreeState.lean) · [ReflectionBox](NonzeroQFT/ReflectionBox.lean)
* 固定一个在原点附近等于一的光滑探针，用其二阶矩的平方根给磁化场定标。平移探针平台上的小盒，再对格点求和，得到对所有整数倒数网格一致的 Schwartz 半范数二阶矩界。三维 Hermite 展开把场律实现为可分度量空间上的概率测度，经带紧次水平集的能量控制与 Prokhorov 定理抽出在强对偶上依律收敛的子列。[SelectionBlockSum](NonzeroQFT/SelectionBlockSum.lean) · [HermiteCompactness](NonzeroQFT/HermiteCompactness.lean)
* 先选取盒易感率与半径之比创纪录的整数尺度。立方对称性迫使有正比例的二点关联质量位于一侧远离反射平面的壳层。一个固定测试函数在这些尺度上有一致的正反射矩下界。再从这些尺度抽取紧子列。Wick 上界控制所有阶的混合矩，因而该固定测试的正下界传递到同一极限场。自由盒自旋翻转给出居中性。[Selection](NonzeroQFT/Selection.lean) · [WickGrowth](NonzeroQFT/WickGrowth.lean) · [Center](NonzeroQFT/Center.lean)
* 用加权关联界在联合 Schwartz 测试空间构造连续线性泛函，并识别其在乘积测试上的值。构造可用细于所选子列尾滤子的超滤子。场律及全部混合矩本身均沿原子列收敛。格点场的反射正性、置换对称性与其余解析估计给出题面指定的 OS 族。[OSLattice](NonzeroQFT/OSLattice.lean) · [ProbeLimit](NonzeroQFT/ProbeLimit.lean)

* 双自旋展开把每条键化为有限个有标记的边副本。固定总流后，沿连接源点的路径交换颜色，得到配对递推及有限盒 Wick 上界，允许重复插入。固定镜面自旋后的 FKG 比较给出易感率所需的盒平均界。聚类由有限自旋正相关、截断、跨盒协方差的衰减与矩界推出。[CurrentStep](NonzeroQFT/CurrentStep.lean) · [SelectionSusceptibility](NonzeroQFT/SelectionSusceptibility.lean) · [OSInfrared](NonzeroQFT/OSInfrared.lean)
* 在创纪录尺度上，对每个正阶矩，紧集内靠近任意一条碰撞对角线的质量随邻域缩小而一致趋于零。因此分离点上的旋转恒等式决定完整分布的旋转恒等式。自旋翻转已使奇数阶矩消失。对于偶数阶，格点四分之一转的周期性与下面的整函数增长界共同推出角轨道为常数。[SelectedLimit](NonzeroQFT/SelectedLimit.lean) · [ContactRotation](NonzeroQFT/ContactRotation.lean) · [Angular](NonzeroQFT/Angular.lean)

## 显式假设

主定理保留两个已发表的模型估计作为参数。$G(x)$ 是临界自由态下原点和格点 $x$ 的二点关联，$\chi(r)$ 是 $G$ 在半径 $r$ 的格点立方体上的和。

| 输入 | 数学内容和出处 |
|---|---|
| 临界气泡和发散 | $\sum_{x\in\mathbb Z^3}G(x)^2=\infty$。Duminil-Copin–Panis 以易感率发散定义临界点，将其用于题面的正边界自发磁化阈值依据 Ising 锐性定理。[定理 1.8](https://arxiv.org/html/2404.05700v2#S1.ThmThm8) · [Aizenman–Barsky–Fernández](https://webspace.science.uu.nl/~ferna107/papers/_87_ABF_JSP.pdf#page=3) |
| 跨尺度红外界 | 对每个临界自由态，存在 $C>0$，使所有整数 $1\le k\le r$ 满足 $\chi(r)/r^2\le C\,\chi(k)/k^2$。该界用于空间聚类与插入链的协方差估计。[Lean 定义](NonzeroQFT/SelectionInfrared.lean) · [Aizenman–Duminil-Copin，定理 5.6](https://arxiv.org/html/1912.07973v4#S5.Thmtheorem6) |

工程另证，Duminil-Copin–Panis 定理 1.3 的轴向下界只要在任意大的距离上成立，就推出所需气泡和发散。对红外界，Lean 已将问题归约到统一常数的次临界估计，并通过有限盒相关函数关于逆温度的单调性及连续性趋近临界自由态。[轴向下界归约](NonzeroQFT/PublishedBubble.lean) · [临界极限](NonzeroQFT/PublishedInfrared.lean)

另有一条已核验的充分条件。对同一个临界自由态，只要 $cn≤χ(n)≤Cn^2$（下界允许从某个半径起成立），便可选取同时控制所有较小尺度和较大尺度的半径序列。三维点态界 $c/r^2≤G(x)≤C/r$ 通过对立方壳求和满足该条件。两条证明的结论使用相同的题面定义。[选尺度](NonzeroQFT/BalancedScale.lean) · [由单尺度界推出命题 A](NonzeroQFT/BalancedLimit.lean)

## 全部阶的旋转

1. 对紧支撑测试多项式的有限立方轨道，原生镜面反射正性给出正矩阵联合谱测度。将关联乘以 Yukawa 核后，横向 Fourier 变换由正壳卷积的能量纤维表示。两条对角轴上的全纯分支延拓到共同的复楔形域；对角截面包含一个完整圆盘。跨虚轴的两侧取同一解析值，从而排除低于横向动量的谱质量。去掉正则化和时间延迟，得到 $H\ge |P_1|,H\ge |P_2|$，并在同一多项式 OS 空间上构造前向复管域内的全纯收缩半群。[谱测度](NonzeroQFT/SpectralPacketNativeFrame.lean) · [Fourier 楔形域](NonzeroQFT/SpectralWedge.lean) · [实际场的谱锥](NonzeroQFT/SpectralJumpPacketCone.lean) · [平移半群](NonzeroQFT/TranslationOperator.lean)
2. 在任意两两互异的构形上，各阶光滑化矩沿全部正半径趋零时收敛到同一实解析密度。这一结论包括多个点在坐标轴上投影重合的构形。复旋转后的时间余量随虚角高度按 $e^{-|b|}$ 衰减，二点短距界的指数为三。结合立方对称的四分之一转周期，得到本题定标下的二点旋转不变性。[分离解析性](NonzeroQFT/RegularitySeparated.lean) · [二点旋转](NonzeroQFT/TwoPointTubeRotation.lean)
3. 对更高偶数阶，等间距插入链的 Wick 界给出自伴点插入 $A_t$ 的双指数谱尾。用有界谱截止构造有序的复点簇向量，并在实轴上识别为真实场的点簇。低一偶数阶的旋转不变性控制两个端点向量的范数。两个中间插入的截止误差经矩形估计传播到虚角高度 $b$，得到 $C_x(1+|b|)e^{3|b|}$。该界的指数型为三，首个非恒定四分之一转 Fourier 模式的指数型为四，故角轨道恒定。对点数归纳，再由碰撞集零质量推到完整的联合矩分布。[点插入](NonzeroQFT/InsertionActual.lean) · [有序簇向量](NonzeroQFT/OrderedProductActual.lean) · [高度估计](NonzeroQFT/AngularPhysicalBoundsHeight.lean) · [高阶归纳](NonzeroQFT/AngularMiddleActual.lean) · [旋转手稿](https://github.com/ACACIA0047/ising-model/blob/36e3c9e22d37d20ee714ba5ce6797b92056a3e5d/research/critical-3d-ising-conformal-limit-gpt-6-astra-pro-3.3.4/work/rotation-audit.md)

## 核验

从本目录运行以下命令。依赖恢复、版本和本地缓存用法见[构建说明](SETUP.md)。工程保留了移植源码的版本和许可。[Hermite 源码](vendor/gaussian-field/ORIGIN) · [Bochner 定理](vendor/bochner/ORIGIN) · [OSforGFF 的标量 Laplace 积分](NonzeroQFT/SpectralYukawaLaplace.lean) · [OSforGFF 许可证](vendor/osforgff/LICENSE) · [Hilbert6 谱演算](vendor/hilbert6/ORIGIN.md)

```sh
lake build
printf '%s\n' 'import NonzeroQFT' '#print axioms ConstructiveQFT.Model.Ising3D.ScalingLimit.exists_nonzero_qft_limit' | lake env lean --stdin
lake comparator --config comparator.json --inadvisably-no-sandbox
```

第三条命令是题面指定的 macOS 核验方式。主定理还有前提时，Comparator 会报告声明不匹配。Linux 可使用默认沙箱并省略最后一个选项。

主定理的 `#print axioms` 实测结果为 `propext`、`Classical.choice`、`Quot.sound`。
