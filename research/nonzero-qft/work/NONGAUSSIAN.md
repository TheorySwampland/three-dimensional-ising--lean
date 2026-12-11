# 命题 B 的证明状态

题面为 [Challenge.lean 中的 B](https://github.com/ACACIA0047/constructive-qft-comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Challenge.lean#L16-L19) 和 [Auxiliary.NonGaussianity](https://github.com/ACACIA0047/constructive-qft-comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Auxiliary/NonGaussianity.lean)。二者与 A 使用同一固定版本。工程中的证明不导入含占位证明的题面模块。

## 已接通的证明

[Power](../output/NonGaussianQFT/Power.lean) 在给定临界自由态 ν 的条件 `HasSupervolumeSusceptibility ν` 下给出题面 B 的结论，以及对任意归一化探针的辅助结论。条件的含义是对某个 $0<δ<1$，$χ(n)^2/n^{3+δ}$ 在自然数上无界。这里 $χ$ 是 A 使用的完整闭立方盒易感率。两条证明共用一个严格递增整数序列，网格为其倒数。

* [有限图](../output/NonGaussianQFT/Current/Fourth.lean)和[热力学极限](../output/NonGaussianQFT/Thermodynamic.lean)无条件给出 `CriticalState.hasFourthCumulantBound`。把电流占据数分成零、奇数、正偶数三类。保护已探查的边做换色，利用三个配对中至少两个可行，得到公共访问点的下界。用两个区域的配分函数比较删去多余的无源颜色，再作二阶矩估计。证明对重合插入、零方差和非连通有限图同样有效。
* [记录尺度](../output/NonGaussianQFT/RecordScale.lean)使历史最高比值与 A 的平衡尺度同时成立。[气泡和](../output/NonGaussianQFT/Bubble.lean)在这些尺度上至多为 $Cχ(n)^2/n^3$。[四阶亏损](../output/NonGaussianQFT/Binder.lean)给出正的、与尺度无关的下界。
* [共同极限](../output/NonGaussianQFT/Detection.lean)在同一子列构造 OS 场。由[无对角质量](../output/NonGaussianQFT/Separation.lean)和[四阶分拆公式](../output/NonGaussianQFT/Connected.lean)得到四个两两分离、紧支撑的测试函数。[探针变换](../output/NonGaussianQFT/ProbeTransfer.lean)保留网格，[高斯矩判据](../output/NonGaussianQFT/GaussianMoment.lean)也包括方差为零的高斯律。

2026-12-11 执行 `lake build NonGaussianQFT.Power` 成功。对格点四阶不等式与两条条件结论检查公理均只列出 `propext`、`Classical.choice`、`Quot.sound`。条件尚未消去时不把同名题面声明列为已证明。
