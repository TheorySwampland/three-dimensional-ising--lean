# 形式弧与收敛矩阵

2026-12-15 UTC。下述为正在实现的算法，各处是否已证请看编译记录。目录 [Approx](../output/UniqueCFT/Analysis/Rigidity/Approx/) 和 [Arc](../output/UniqueCFT/Analysis/Rigidity/Arc/)，命名空间 UniqueCFT.Rigidity.Approx 与 Arc。只在本单元使用。变量类型 σ、τ、δ 均为 Type，有限。为参数便利，变量数归纳优先用 Nat.card 和 Option。

## 代数

检查所有长度 n+1 复 jet 上 f=0 的弧，阶数上限 N 对应一份共同矩阵。有限线性紧致提供同常数项的单份形式解。对每个 h 为 g Df 的反对称项，已构造如下证明。若 h 不整依赖于 f 的理想，在添加 fᵢ/h 的环上取各比值均零的闭点，得到同剩余域的局部整环。取 h 保持非零的一维商，分式域中正规化。模非零主理想的长度上界给正规化环 Noetherian。取闭点局部化为离散赋值环，只需保留 h 的首个非零阶。此时全部 fᵢ 均为零，违反 jet 测试。整依赖写成有限多项式关系，除 g 外另引系数变量。相应入口为 Arc.formal_dependent 与 Arc.approximate_pairing。

## 收敛

令 PS σ 是 MvPowerSeries σ ℂ，使用零常数项代入和 MvPowerSeries.subst。Conv 对小正半径上的全部有限绝对和给共同上界，子代数为 convergent σ。对最后变量 t 轴阶 d 的除法，取 t 的权 1、其余 d+1。去掉 t^d 首项后的 Gauss 和为 o(r^d)，形式除法的有限前缀即可吸收卷积余项，得商和余式收敛。对正则变量和非零未选坐标的换元均用可逆多项式剪切。

## 逼近

证明无独立参数的 Artin 逼近。有限个 F : PS σ 收敛，Z : σ → PS τ 零常数且满足 F(Z)=0。任给 N 找同样的收敛 Z'，在所有总次小于 N 的项相等。按 τ 的基数归纳，空源用零解。有限多项式带收敛系数的特例把原 τ 作为 Z 的一部分，一阶保持后取收敛逆。一般非零常数的未知量先减常数。

1. gaussian 负责 Resolution。按靶维数，取非零方程正则化并用收敛准备。实际形式点上选最低次数关系，清除首系数幂后余项系数都在降维核里，伪除和零特征给非零对角导数。结果允许换坐标后回代和一个非零条件 s。主端将以逐项相等的截断接 Resolution。
2. 对 Triangular g j W，令 h 是各对角导数的积再乘一个源变量，故非零且常数零。对源作可逆剪切，在最后变量 t 的轴阶为 d>0。正式准备给 h(W)=A u，其中 A 是 d 次首一 distinguished 多项式，u 是单位。取 L≥N+n+4。各 W_k 按 A^L 除得次数小于 Ld 的 P_k。所有 g_i(P) 被 A^L 整除，而 h(P) 被 A 整除，商仍为单位。
3. plane_entropy 负责把 A 和 P 的有限系数作为较低维未知函数，常数项分离。一般变量为较低维源和这些系数的新变量。使用收敛除法，分别把 g_i(P) 除以 A^L、h(P) 除以 A。要求余式每个系数为零，这就是低维的有限收敛方程。原形式解成立由形式除法唯一性。归纳取解时使系数截断相合到 max N (d+1) 或更高，得到收敛 A'、P'。整除关系对代入后仍成立，h(P') 与 A' 同轴阶，商为单位。
4. 主端接三角修正。设 a=A'，原近似点 P' 的全部对角导数均整除 a，而残量都被 a^L 整除。逐个按 j_i 修正，已解方程不变。每次降两阶即可，始终保留至少 a² 接触。若单一导数 d_i 整除 a，误差可写成 d_i²·a^(L−2)·c，借助 coulomb 的单方程收敛 Hensel 解得修正被 a^(L−2) 整除。其余导数只改变 a² 的倍数，继续整除 a。最后保留 N 阶，反剪切至原坐标，取 N 足以使 s 的某非零项保留。
5. conformal_gap 接 PreservesConstants 与多项式版本，euclidean 接收敛逆、代入与导数。finite_mixing 接形式 WPT 和剪切，direct_ising 接收敛除法，coulomb 接单根修正。主端接小半径绝对和、截断相容、三角归纳和总装。scale、undertaking、inversion 接形式级数与实际解析场及逐项范数还原。hankel、law、rigidity_gap 接有限固定环与物理 Taylor。
