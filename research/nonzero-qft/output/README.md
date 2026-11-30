# 三维 Ising 模型的非零 QFT 子列

本工程给出命题 A 的条件定理 `ConstructiveQFT.Model.Ising3D.ScalingLimit.exists_nonzero_qft_limit`。结论、模型、强 Schwartz 对偶的拓扑和 OS 公理均直接使用固定提交的题面定义。主模块仅导入题面基础定义，不调用题面中留有占位符的挑战或辅助定理。[解答](NonzeroQFT/Challenge.lean) · [原题](https://github.com/ACACIA0047/constructive-qft-comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Challenge.lean#L11-L15)

## 陈述

存在一个临界自由边界 Gibbs 态、一列趋于零的正网格和正的确定性场单位，使得重标度的格点磁化场在强对偶上依律收敛到场律 μ。对同一子列，每组实 Schwartz 测试函数的混合矩都收敛。极限场居中，联合矩分布欧氏不变，其在碰撞对角线处平坦的测试函数上的限制满足标量 OS 公理与 OS II 增长界。某个支撑在正时间半空间的紧支撑实测试函数具有严格正的反射二点矩。[题面数学表述](https://github.com/ACACIA0047/constructive-qft-comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/problem/ising-3d/scaling-limit/statement.md#a-nonzero-qft)

## 证明

* 将盒 Gibbs 权重写成自旋乘积的指数，证明有限铁磁图上的 Griffiths 不等式。盒自旋矩随体积单调，有限柱集由自旋乘积展开，因此自由盒测度有唯一热力学极限。固定时间零层后，两半盒的权重分解，反射型成为半盒期望的模方；反射正性通过自由盒弱极限传递给格点场。[GriffithsBox](NonzeroQFT/GriffithsBox.lean) · [FreeState](NonzeroQFT/FreeState.lean) · [ReflectionBox](NonzeroQFT/ReflectionBox.lean)
* 固定一个在原点附近等于一的光滑探针，用其二阶矩的平方根给磁化场定标。平移探针平台上的小盒，再对格点求和，得到对所有整数倒数网格一致的 Schwartz 半范数二阶矩界。三维 Hermite 展开把场律实现为可分度量空间上的概率测度，经带紧次水平集的能量控制与 Prokhorov 定理抽出在强对偶上依律收敛的子列。[SelectionBlockSum](NonzeroQFT/SelectionBlockSum.lean) · [HermiteCompactness](NonzeroQFT/HermiteCompactness.lean)
* 先选取盒易感率与半径之比创纪录的整数尺度。立方对称性迫使有正比例的二点关联质量位于一侧远离反射平面的壳层。一个固定测试函数在这些尺度上有一致的正反射矩下界。再从这些尺度抽取紧子列。Wick 上界控制所有阶的混合矩，因而该固定测试的正下界传递到同一极限场。自由盒自旋翻转给出居中性。[Selection](NonzeroQFT/Selection.lean) · [WickGrowth](NonzeroQFT/WickGrowth.lean) · [Center](NonzeroQFT/Center.lean)
* 用加权关联界在联合 Schwartz 测试空间构造连续线性泛函，并识别其在乘积测试上的值。构造可用细于所选子列尾滤子的超滤子。场律及全部混合矩本身均沿原子列收敛。格点场的反射正性、置换对称性与其余解析估计给出题面指定的 OS 族。[OSLattice](NonzeroQFT/OSLattice.lean) · [ProbeLimit](NonzeroQFT/ProbeLimit.lean)

## 显式假设

下表列出各项输入使用的对象和出处。手稿中的推导仍需在 Lean 中消去相应参数。

| 输入 | 意义与出处 |
|---|---|
| `SelectionMMS` | 临界轴向二点关联随距离非增。一般格点二点关联介于用一范数和最大范数取轴向距离的两项之间。[Messager–Miracle-Solé 不等式，脚注 1](https://arxiv.org/pdf/2404.05700v2#page=3) |
| 临界气泡和发散 | 原点与格点自旋相关函数的平方在全格点上不可和。[Duminil-Copin–Panis，定理 1.8](https://arxiv.org/html/2404.05700v2#S1.ThmThm8) 使用易感率临界点，与题面的正边界自发磁化阈值的对应依据[临界点锐性定理](https://webspace.science.uu.nl/~ferna107/papers/_87_ABF_JSP.pdf#page=3)。 |
| `HasFreeBoxWickBound` | 每个有限自由盒上的偶阶自旋矩以所有配对的二点矩乘积之和为上界，允许重复插入点。[Aizenman，定理 12.1](https://doi.org/10.1007/BF01205659) · [配对形式，式 (6.44)](https://arxiv.org/pdf/1912.07973#page=42) |
| 欧氏对称缺陷 | 在所选网格上，对每个联合测试函数及其刚性运动，格点矩之差趋于零。[手稿的对称性推导](https://github.com/ACACIA0047/ising-model/blob/36e3c9e22d37d20ee714ba5ce6797b92056a3e5d/research/critical-3d-ising-conformal-limit-gpt-6-astra-pro-3.3.4/work/rotation-audit.md) |
| 空间聚类 | 两组联合测试函数的空间平移距离足够大时，格点联合矩与两矩之积的差在细网格上任意小。[聚类手稿](https://github.com/ACACIA0047/ising-model/blob/36e3c9e22d37d20ee714ba5ce6797b92056a3e5d/research/critical-3d-ising-conformal-limit-gpt-6-astra-pro-3.3.4/work/clustering.md) |

## 核验

从本目录运行以下命令。依赖恢复、版本和本地缓存用法见[构建说明](SETUP.md)。移植的 Hermite 源码附有[来源](vendor/gaussian-field/ORIGIN)和[许可证](vendor/gaussian-field/LICENSE)。

```sh
lake build
printf '%s\n' 'import NonzeroQFT' '#print axioms ConstructiveQFT.Model.Ising3D.ScalingLimit.exists_nonzero_qft_limit' | lake env lean --stdin
lake comparator --config comparator.json --inadvisably-no-sandbox
```

第三条命令是题面指定的 macOS 核验方式。主定理还有前提时，Comparator 会报告声明不匹配。Linux 可使用默认沙箱并省略最后一个选项。

主定理的 `#print axioms` 实测结果为 `propext`、`Classical.choice`、`Quot.sound`。
