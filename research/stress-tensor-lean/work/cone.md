# 双镜正锥与三阶重数

[入口](../output/StressTensor/Cone/Main.lean) · [球壳转移](../output/StressTensor/Cone/Transfer.lean) · [单位元碰撞](../output/StressTensor/Cone/Fusion.lean) · [核查](../output/StressTensor/Cone/Verify.lean) · [下游](mirror.md)

## 接口

`StressTensor.Cone.simple hμ hcf h` 给 `Shear.Simple hμ hcf.1`。固定临界态、方差单位及子列极限 `hμ`，其共形性为 `hcf`。`h` 为 v2 的原磁场见证，可以与子列极限使用不同的场单位。`StressTensor.Cone.simple_on_probe h p ha` 直接给出该见证在任一方差探针 `p` 和任一趋零正格距序列 `ha` 下的三阶重数上界。

[Bridge](../output/StressTensor/Cone/Bridge.lean) 对两枚三阶态和一枚非零、反射不变的磁态使用[解析分离](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261211-scale-rigidity/mirror/independent.md)。[Separation.separated_matrix](../output/StressTensor/Separation/Main.lean) 已证明，球壳开正象限中任意阶同轨配对矩阵元为零就推出所有分离配对矩阵元为零。三阶重数上界本身不要求剪切方向非零，实际非零方向由 [Lower](../output/StressTensor/Lower/Main.lean) 使用分离磁窗读数供给。

## 证明

* [Lattice](../output/StressTensor/Cone/Lattice.lean) 在每个正格距上识别真实折叠磁窗。第四种双奇颜色沿用负号。借助 [Route](route.md) 的有限盒正性，用有界连续截断与二阶矩把任意有限阶窗乘积的加权非负性传到磁场极限，见 [Positive](../output/StressTensor/Cone/Positive.lean)。权重只需是有界非负函数，可由折叠颜色平方的有限读数依概率逼近。
* [Source](../output/StressTensor/Cone/Source.lean) 用带权外窗测试界定球面正锥。对外窗施加伸缩、第三坐标反射和前两轴互换，仍可使用同一测试类。由球面 Markov 分离和 [Shear](../output/StressTensor/Shear/Main.lean) 的低模排除，正向伸缩并补回三次幂收敛到同锥的三阶截面。
* [Nonzero](../output/StressTensor/Cone/Nonzero.lean) 从任意非零三阶态出发，在单位球两侧各取一组能检测它的磁窗。第三坐标反射和前两轴互换取平均后，保留与剪切态的配对。内窗给非零原锥点，外窗给非零对偶点。若原对偶非零点必有严格正配对，则 Hilbert 空间投影排除两个正交非零方向，见 [Boundary](../output/StressTensor/Cone/Boundary.lean)。
* [Transfer](../output/StressTensor/Cone/Transfer.lean) 在夹层插入任意仿射平移后的平方。原对偶正交时，所得二次式的最高次系数为零，所以一次项为零。[Vanishing](../output/StressTensor/Cone/Vanishing.lean) 先截断再取极限，只需原插入二阶矩。[Orbit](../output/StressTensor/Orbit/Products.lean) 提供同一格点耦合的单窗载入和多窗乘积矩界。
* [Pairs](../output/StressTensor/Cone/Pairs.lean) 先固定中心窗宽度，再让每个磁点的平滑半径趋于零。以两层单位质量积分控制有限个分离分支，得到原对偶接触时所有同轨配对矩阵元为零，含空积。对分离配对的消去由 [Color](../output/StressTensor/Color/Realization.lean) 完成。
* [Fusion](../output/StressTensor/Cone/Fusion.lean) 为解析分离独立提供单位元通道。两枚非单位配对共有十六项，十二项在碰撞极限保持分离，四项经球面传递留下磁态范数平方乘同一枚单位元配对。传递极限使用 [ParityBridge](../output/StressTensor/ParityBridge/Vacuum.lean) 与 [Shear](../output/StressTensor/Shear/Matrix/Collision.lean)。

## 核查

从本单元 `output/` 执行 `./check StressTensor/Cone/Verify.lean`。已逐文件通过共享增量检查，二十四条关键声明的公理依赖均只有 `propext`、`Classical.choice`、`Quot.sound`。此处未运行 Comparator。
