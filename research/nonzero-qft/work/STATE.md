# 命题 A 的形式化状态

本单元使用题面提交 `3cb1ac6f220125060ea5463d13f57245c1469758`。解答为 `NonzeroQFT.Challenge` 中的同名条件定理。陈述、显式假设及出处、证明结构与核验命令见[交付说明](../output/README.md)。[来源记录](../input/SOURCE.md)保留了固定版本的题面、证据和相关 Lean 仓库调研。

## 核验结果

* 在 `output/` 运行 `lake build` 通过。对主定理运行 `#print axioms` 得到 `propext`、`Classical.choice`、`Quot.sound`。科学假设都是声明的参数。
* 已用固定提交的脚本生成并保存[Comparator 配置](../output/comparator.json)。原题 Comparator 对带显式前提的声明报告 `Challenge and solution theorem statement do not match`。无条件 A 的验收尚未通过。

## 已证明

* [GriffithsBox](../output/NonzeroQFT/GriffithsBox.lean)与[FreeState](../output/NonzeroQFT/FreeState.lean)从自由有限盒的权重证明 Griffiths 不等式、热力学极限存在唯一及弱收敛。与单自旋翻转、关联函数的几何对称性结合，得到格点场的中心性、关联非负和平移不变性。
* [Magnetization](../output/NonzeroQFT/Magnetization.lean)证明每个正网格上的自旋 Dirac 级数在强对偶上一致收敛；格点场关于自旋配置连续。[ReflectionBox](../output/NonzeroQFT/ReflectionBox.lean)用时间零层分解，证明有限自由盒的反射正性并传递到极限态。
* [HermiteCompactness](../output/NonzeroQFT/HermiteCompactness.lean)给出无条件的子列紧性，适用于固定探针和任意严格递增正整数半径序列。证明依次使用平移分块的统一方差半范数界、三维 Hermite 展开、紧能量次水平集和 Prokhorov 定理。这一范围足以容纳所选的易感率创纪录尺度。
* [SelectionGibbs](../output/NonzeroQFT/SelectionGibbs.lean)从 MMS 比较与气泡和发散推出创纪录尺度存在。[Selection](../output/NonzeroQFT/Selection.lean)给出一个固定正时间测试函数的严格正的极限反射矩。格点方差只在单一紧支撑探针上定标。[ProbeLimit](../output/NonzeroQFT/ProbeLimit.lean)构造原题中的正场单位。
* [WickGrowth](../output/NonzeroQFT/WickGrowth.lean)从有限盒自旋 Wick 不等式推出同一子列上的全部混合矩收敛和联合 OS II 增长控制。[OSLattice](../output/NonzeroQFT/OSLattice.lean)构造联合矩分布并验证 OS 公理。

## 继续方向

目前主定理还依赖 MMS、临界气泡发散、有限盒 Wick 上界和所选子列上的欧氏对称及聚类估计。优先将以下在研模块接入主定理，再核对当前声明与交付说明。

* 用格点平移与坐标反演消去相应的对称输入。对真正的连续旋转，需要所有偶数阶的证明。已有独立 Lean 工作建立了易感率归一化二点差分测度的旋转不变性。[Qiu，固定版本的二点定理](https://github.com/whyihaveyou/rp-rotation-lean/blob/d356bb2f5c5a5966d608cc900ccd372c81373389/MathlibProbe/IsingTwoPointRotation.lean#L16-L35)
* 用有限格点 FKG 比较、跨尺度红外界和概率截断推出带平移的多项式矩聚类，再推广到联合紧支撑测试函数。
* 有限自由盒 Wick 界在文献中已证明。正在用双随机流的切换恒等式消去该输入。具体草稿见本单元 `draft/`。
