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

## 尚待消去的条件

主定理依赖临界气泡和发散、跨尺度红外界和 `SelectedAngularEstimate`。前两项是已发表的临界格点模型结论。第三项只涉及创纪录子列的正偶数阶。分离构形上的可测密度及其局部本质有界性已证明。仍须为实际密度构造所需的复角插值，并证明手稿式 (A50) 的增长界。详见[数学陈述与出处](../output/README.md)。

* [CurrentStep](../output/NonzeroQFT/CurrentStep.lean)已消去有限盒 Wick 假设。[SelectionSusceptibility](../output/NonzeroQFT/SelectionSusceptibility.lean)用原生镜面比较消去了原先的 MMS 输入。[OSInfrared](../output/NonzeroQFT/OSInfrared.lean)从跨尺度红外界推得所需空间聚类。
* [ContactWick](../output/NonzeroQFT/ContactWick.lean)排除了创纪录子列上各阶碰撞对角线的质量。[Angular](../output/NonzeroQFT/Angular.lean)证明带式 (A50) 增长的四分之一转周期整函数必为常数，再用[ContactRotation](../output/NonzeroQFT/ContactRotation.lean)推广到所有测试函数。[AngularAELimit](../output/NonzeroQFT/AngularAELimit.lean)只使用每个固定角上几乎处处的可数插值数据。
* [JointMeasureDensity](../output/NonzeroQFT/JointMeasureDensity.lean)从有限盒 Wick 界、分离紧区上的格点系数界及黎曼和构造分离构形上的可测密度。[ContactMeasure](../output/NonzeroQFT/ContactMeasure.lean)给出创纪录子列全空间上的绝对连续性。
* [HankelMollification](../output/NonzeroQFT/HankelMollification.lean)已建立手稿 §5.1 所需的严格切割估计。在格点原生镜面的法向上，两个分离簇的混合矩允许半平面内的全纯平移，界对支撑缩小的单位质量光滑化函数一致。该证明从实际子列的场律、原生反射正性与分离区上的密度上界出发。
* [AngularTube](../output/NonzeroQFT/AngularTube.lean)证明式 (A20) 的复旋转管域余量。[AngularRectangle](../output/NonzeroQFT/AngularRectangle.lean)把实底边的双指数截止误差传播到高度 b，结合几何级数尺度上的求和得到随 b 至多线性增长的损失。[AngularStripTrace](../output/NonzeroQFT/AngularStripTrace.lean)将已满足增长界的有序构形局部角条带粘合成全平面的整函数。
* 当前缺口位于上述两端之间。法向簇平移的全纯性还需扩展到手稿 §3 的联合能量与横向动量谱锥、§5 的多点解析传播，以及 §§6–8 中两个中间点插入的谱截止构造。尤其需要证明真实格点场所给的矩阵元满足 (A45) 和 (A46) 的边界估计。已核验的矩形引理可直接消费这些估计。[手稿](https://github.com/ACACIA0047/ising-model/blob/36e3c9e22d37d20ee714ba5ce6797b92056a3e5d/research/critical-3d-ising-conformal-limit-gpt-6-astra-pro-3.3.4/work/rotation-audit.md)
* 已有独立工作证明易感率归一化的二点差分测度旋转不变。要复用它，需将其格点二点核、网格归一化及测度与本工程识别，且其定理只覆盖二阶。[Qiu 的二点定理](https://github.com/whyihaveyou/rp-rotation-lean/blob/d356bb2f5c5a5966d608cc900ccd372c81373389/MathlibProbe/IsingTwoPointRotation.lean#L16-L35)
* `draft/` 中有一条利用实张量确定性来证明复张量稠密性的备选路线，以及从次高斯矩母函数得到阶乘增长估计的独立证明。
