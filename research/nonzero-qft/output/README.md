# 三维 Ising 模型的非零 QFT 子列

本工程给出命题 A 的条件定理 `ConstructiveQFT.Model.Ising3D.ScalingLimit.exists_nonzero_qft_limit`。结论、模型、强 Schwartz 对偶的拓扑和 OS 公理均直接使用固定提交的题面定义。主模块仅导入题面基础定义，不调用题面中留有占位符的挑战或辅助定理。[解答](NonzeroQFT/Challenge.lean) · [原题](https://github.com/ACACIA0047/constructive-qft-comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Challenge.lean#L11-L15)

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

下表列出主定理三个尚未消去的参数。G 表示原点与格点自旋的二点关联，χ(r) 表示 G 在半径 r 的格点立方体上的和。前两项为已发表的模型估计。第三项是尚待形式化的手稿论证。

| 输入 | 数学内容和出处 |
|---|---|
| 临界气泡和发散 | G(x)² 在三维整数格点上不可和。文献使用易感率临界点，和题面正边界自发磁化阈值的对应依据锐性定理。[Duminil-Copin–Panis，定理 1.8](https://arxiv.org/html/2404.05700v2#S1.ThmThm8) · [Aizenman–Barsky–Fernández](https://webspace.science.uu.nl/~ferna107/papers/_87_ABF_JSP.pdf#page=3) |
| 跨尺度红外界 | 存在常数 C，使正整数 k ≤ r 满足 χ(r)/r² ≤ C χ(k)/k²。该估计用于空间聚类。[Aizenman–Duminil-Copin，定理 5.6](https://arxiv.org/html/1912.07973v4#S5.Thmtheorem6) |
| 分离点的角向解析估计 | 对所选切向场律的规范矩密度，从二阶开始，每当上一偶数阶在分离构形上旋转不变，下一偶数阶在泛型构形的每个实角附近就存在竖直条带内的全纯函数 F。它在实轴上等于旋转后的矩密度。该函数满足 $\lvert F(α+ib)\rvert≤C_x(1+\lvert b\rvert)e^{3\lvert b\rvert}$。常数可依赖构形。参数仅用于易感率创纪录且产生正反射范数的子列。[角向归纳条件及其等价性](NonzeroQFT/AngularHigher.lean) · [精确插值](NonzeroQFT/AngularAEOrbit.lean) · [旋转手稿，第 4–8 节及式 (A50)](https://github.com/ACACIA0047/ising-model/blob/36e3c9e22d37d20ee714ba5ce6797b92056a3e5d/research/critical-3d-ising-conformal-limit-gpt-6-astra-pro-3.3.4/work/rotation-audit.md) |

联合矩的可测密度已在 Lean 中构造出来。它在分离紧区域局部本质有界。所选记录还排除了碰撞集上的奇异质量。角向条件在更换几乎处处相等的密度代表后保持成立。手稿使用分离点连续代表与稠密构形上的估计，工程证明了这套条件蕴含表中较弱的插值条件。[JointMeasureDensity](NonzeroQFT/JointMeasureDensity.lean) · [ContactMeasure](NonzeroQFT/ContactMeasure.lean) · [AngularAEComparison](NonzeroQFT/AngularAEComparison.lean)


## 角向估计的进度

在坐标投影均无重合的开满测集上，规范密度是光滑化矩在全部正半径趋零时的极限，并且局部 Lipschitz。严格切割两簇后，整体平移一簇给出有界的半平面全纯延拓。[Regularity](NonzeroQFT/Regularity.lean)

对实际切向场的紧支撑多项式，工程已构造带正确反射指标的正矩阵联合谱测度，统一表示所有正时间和横向实位移。Yukawa 正则化对应能量动量空间的正壳卷积。对角坐标的两个 Fourier 分支满足 (A9) 时，可用移线、Plancherel 和 Fourier 反演得到共同全纯楔形域；其圆盘截面跨过虚轴可排除相应低能谱质量。[SpectralPacketNativeFrame](NonzeroQFT/SpectralPacketNativeFrame.lean) · [SpectralYukawaFiberFourier](NonzeroQFT/SpectralYukawaFiberFourier.lean) · [SpectralWedge](NonzeroQFT/SpectralWedge.lean) · [SpectralJumpPolarizationTrace](NonzeroQFT/SpectralJumpPolarizationTrace.lean)

实际正时间紧支撑多项式的零延迟谱已满足两条坐标谱界，因而反射关联具有 (A17) 全纯收缩估计。工程已证明所有阶在每个分离构形上的联合实解析性、同一多项式 OS 空间上平移算子的全纯性，以及真实二点密度在所有坐标平面旋转下的逐点不变性。光滑化点插入链具有定量矩上界。高阶旋转尚需在同一 OS 空间构造并识别有序簇向量、点插入及其谱截止。利用这些对象的实端点尾界，可以控制仅含两个截止算子的角向矩阵元。[实际场的谱锥](NonzeroQFT/SpectralJumpPacketCone.lean) · [分离解析性](NonzeroQFT/RegularitySeparated.lean) · [二点旋转定理](NonzeroQFT/TwoPointTubeRotation.lean) · [插入链估计](NonzeroQFT/InsertionBound.lean) · [角向矩阵元](NonzeroQFT/AngularInsertion.lean)

## 核验

从本目录运行以下命令。依赖恢复、版本和本地缓存用法见[构建说明](SETUP.md)。工程保留了移植源码的版本和许可。[Hermite 源码](vendor/gaussian-field/ORIGIN) · [Bochner 定理](vendor/bochner/ORIGIN) · [OSforGFF 的标量 Laplace 积分](NonzeroQFT/SpectralYukawaLaplace.lean) · [OSforGFF 许可证](vendor/osforgff/LICENSE)

```sh
lake build
printf '%s\n' 'import NonzeroQFT' '#print axioms ConstructiveQFT.Model.Ising3D.ScalingLimit.exists_nonzero_qft_limit' | lake env lean --stdin
lake comparator --config comparator.json --inadvisably-no-sandbox
```

第三条命令是题面指定的 macOS 核验方式。主定理还有前提时，Comparator 会报告声明不匹配。Linux 可使用默认沙箱并省略最后一个选项。

主定理的 `#print axioms` 实测结果为 `propext`、`Classical.choice`、`Quot.sound`。
