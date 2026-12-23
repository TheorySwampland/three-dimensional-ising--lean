# 双镜扇区的原格投影

[入口](../output/StressTensor/Mirror/Main.lean) · [固定倍率](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261212-ising-trace-ward/fixed.md) · [固定定标](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261212-ising-trace-ward/unit.md) · [换路](route.md) · [下游](unit.md)

## 结论

[Mirror.exists_scales](../output/StressTensor/Mirror/Basis.lean) 构造同一实半径下的两个非零变单位。对角差 $E_{00}-E_{11}$ 和面元 $E_{01}$ 的原格一圈外预测在每个耦合上强收敛到同一个原生响应，允许任意移动中心和任意固定正外半径。两个单位可以带号。定标极限的正性由[三点式的格点读数](../output/StressTensor/Sign/Positive.lean)独立核定。

输入为原生响应 $P$、共形磁场律、全缩放极限、磁槽强极限 `Joint.MagneticFamily`、三阶双镜空间简单性 `Shear.Simple`、$P.W$ 在面元上的非零性和带非零系数的 `Joint.ShellFusion`。最后两项可以用[磁场响应检测](../output/StressTensor/Shear/Fusion/Main.lean)从分离磁窗读数恢复。[正锥分支](cone.md) 已从同一磁场见证得到简单性。该分支仍需上游构造 $P$ 和分离磁窗读数，接触 Ward 由下游处理。

## 证明

* [Shell](../output/StressTensor/Mirror/Shell.lean) 取格点半径 $\lfloor t\rfloor+1$ 的完整壳作为记录，用临界态的精确分离证明条件预测的塔性质、范数单调和差的单调。[Sector](../output/StressTensor/Mirror/Sector.lean) 和 [Transfer](../output/StressTensor/Mirror/Transfer.lean) 通过同一磁场耦合传递字符和两个壳读数的强极限。
* [Stage](../output/StressTensor/Mirror/Stage.lean) 从三阶径向谱余项得到两个扇区共用的倍率 $B$ 和阈值 $\alpha=\kappa/B^3$。一旦 $a(Bt)\geq\alpha a(t)$，下一步保留因子至少为 $2\alpha$。[Growth](../output/StressTensor/Mirror/Growth.lean) 将一条几何级数下界传到全体充分大的实半径。
* [Seed](../output/StressTensor/Mirror/Seed.lean) 和 [Activate](../output/StressTensor/Mirror/Activate.lean) 对同一个移动磁对比较两个物理外半径 $1,B$。两边的磁单位平方相同，比较时消去。由融合非零和立方外投影的上下界得到严格保留，再固定一个足够长的整数格点对迭代。这个步骤不要求磁场归一化因子具有纯幂渐近。
* [Witness](../output/StressTensor/Mirror/Witness.lean) 用第三轴上距离一、壳半径 $1/8$ 的磁对测试和[原生自配对](../output/StressTensor/Native/Remote.lean)的正性，固定两个扇区的同一个符号。[Nearest](../output/StressTensor/Mirror/Nearest.lean) 将带号强极限相乘，得到正的远端自配对极限。结合[换路下界](../output/StressTensor/Route/Growth.lean)，两种实际模板都满足增长。没有预设它们在低模上的投影非零。
* [Lengths](../output/StressTensor/Mirror/Lengths.lean) 的 `fixed_lengths` 用两种模板到[任意固定长度的比较](../output/StressTensor/Route/FixedFace.lean)，给出固定倍率稿 (4)、(10) 的带号形式。每个固定 $f$ 的真实预测范数 $a_f$ 在全实半径上满足 $a_f(\rho R)/a_f(R)\to\rho^{-3}$。证明先取[固定半径比的极限](../output/StressTensor/Mirror/Fixed.lean)，再由[乘性和立方上界](../output/StressTensor/Mirror/Cubic.lean)确定指数，最后用[二倍比较](../output/StressTensor/Mirror/Sliding.lean)夹住任意两实半径。无需已知定标常数。
* [Scale](../output/StressTensor/Mirror/Scale.lean) 和 [Polarized](../output/StressTensor/Mirror/Polarized.lean) 将强极限精确换回题面一圈张量，保留整体负号与对角差因子二。[Cell](../output/StressTensor/Mirror/Cell.lean) 对任意向外扩张的同字符单元给出 `Unit.Cell.MirrorFit`。
* [Coefficient](../output/StressTensor/Mirror/Coefficient.lean) 的 `cell_scalar` 先给两极化共用的余项指数 $\delta>0$ 和相同的单元估计。固定定标后，若 $t^3\Vert Q_t Z\Vert_2$ 最终有正下界，则每一极化另有线性系数 $A\mapsto c_A$。同一常数适用于所有充分大的起始半径 $r$、支在此立方内的同字符有限读数 $A$ 和所有 $t\ge r$。

$$
 |c_A|\le C r^3\Vert A\Vert_2,\qquad
 \Vert Q_t A-c_A Q_t Z\Vert_2\le C(r/t)^{3+\delta}\Vert A\Vert_2.
$$

[Matching](../output/StressTensor/Mirror/Matching.lean) 通过 $t^3$ 乘预测余项趋零刻画该系数，证明其自然定义域上的唯一性与线性。向全部自旋函数做代数延拓只用于直接求和和取差。[Identity](../output/StressTensor/Mirror/Identity.lean) 证明任意两份正指数的线性系数在同字符局域读数上一致，且模板自身的系数恰为一。自然定义域以外的值没有收敛或范数断言。

## 解析核

[Analytic](../output/StressTensor/Mirror/Analytic.lean) 独立给出 `Mirror.analytic`，处理 [Separation.Rule](../output/StressTensor/Separation/Rule.lean) 的单点解析条件。固定其他读数后，移动点的四个镜像项可共用一个有限除外集，包含原点、其他中心的镜像轨道和固定搭档的一枚镜像。该集合与原开腔窗不交。由[球面单点表示](../output/StressTensor/Shear/Matrix/Single.lean)和径向场在球内的实解析性得到所需的解析延拓。

[Orient](../output/StressTensor/Mirror/Orient.lean) 把每个平面上的成对读数传到四个实际镜像方位，证明传递与径向半群交换、保持范数和真空。

## 单近磁腿

[Noise/Level](../output/StressTensor/Mirror/Noise/Level.lean) 给 `Ward.noiseLeg_level`。在任意给定自旋配置下对同一份真实噪声应用 Cauchy–Schwarz，再用高斯二阶矩，得到乘以探针范数的纯噪声项二次界。[Noise/Move](../output/StressTensor/Mirror/Noise/Move.lean) 同步变换两份噪声，在积分前验证平移、全体立方对称和自旋翻号。[Noise/Main](../output/StressTensor/Mirror/Noise/Main.lean) 的 `Ward.constantLeg_trace` 证明常数探针的磁荷正比于极化矩阵的迹，均值总为零。因此 `Ward.constantLeg_cancel` 适用于所有无迹矩阵，包括反对称矩阵。上述结论只处理单近磁腿中的噪声部分。

## 核查

从本单元的 `output/` 执行 `./check StressTensor/Mirror/Main.lean` 和 `./check StressTensor/Mirror/Verify.lean`。共享增量检查已通过，[验证文件](../output/StressTensor/Mirror/Verify.lean)的 45 个声明仅依赖 `propext`、`Classical.choice`、`Quot.sound`。这项检查只覆盖该分支的已证条件定理。强版总装和 Comparator 核验由主端跟进。
