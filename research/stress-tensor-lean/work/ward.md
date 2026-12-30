# Ward 恒等式

[主入口](../output/StressTensor/Ward/Main.lean)采用 [v1 输入](../input/README.md)中的 Ward 定义（[现行定义](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/QFTModel/Ising3D/QuantumFieldTheory/StressTensor/Definition/Ward.lean)）和[应力稿 v5](https://github.com/ACACIA0047/research-release/blob/main/manuscript/three-dimensional-ising/stress-tensor/v5/en/paper.tex#L956-L988) 的符号。目标是题面中同一插入的全磁阶、任意紧支光滑速度响应。下面各磁腿允许重合或重叠。

## 入口

在 `output/` 导入 `StressTensor.Ward.Main`。[位移主引理](../output/StressTensor/Ward/Response.lean)的 `Ward.displacement h` 只需题面给定的 `h : IsMagneticCFTLimit ν z μ R Δ` 就得到 [Construction.Displacement](../output/StressTensor/Construction/Displacement.lean) 的全部量词。任取磁窗与速度，先选定同一物理盒，全部格距和网格宽度共用。连续插入和分离核均不作为此引理的前提。

`Ward.ward h o hr hm hc hT` 另用磁荷的 `Origin`、尺度条件 `Regime` 与 `Margin`、同一参数对的 `CoarseAgreement` 与 `HasSmearedLimit`，得到原题的 `HasWardIdentity μ Δ T`。这条结论用于已有应力插入。构造插入前的位移步骤可直接使用 `Ward.displacement`。

## 证明

* [两尺度极限](../output/StressTensor/Ward/Limit.lean)用 `Filter.curry`，固定单元物理边长 $h$ 时令格距 $a$ 趋零，之后令 $h$ 趋零。取 $s=\mathrm{oddWidth}(h/a)$、$M=h^{-\omega}$、$t=\lfloor sM\rfloor+1$。每个有限网格的位移恒等式保持所有磁窗重叠。
* [剪切](../output/StressTensor/Ward/Shear.lean)的 `shear_zero` 把真实实验转为 `Contact.affineCut` 半径零的全磁积。[有限误差](../output/StressTensor/Ward/Finite.lean)中，先在两份共同噪声上按中心缩域，再减去同一单元的条件均值。[单近腿](../output/StressTensor/Ward/Lone.lean)用正交性提取唯一局域探针，保留真实噪声与单元增量的乘积，对其余磁腿精确去噪。[单近求和](../output/StressTensor/Contact/NoiseLeg.lean)使用立方对称下无磁荷的有号估计。[双近腿](../output/StressTensor/Ward/Double.lean)由两次逐槽替换和原格磁矩上界获得 $(at)^{9/2}$ 增益。三项费用分别在上述两尺度极限消失。
* [联合消去](../output/StressTensor/Ward/Quadratic/Cancellation.lean)把旋转、带增益伸缩、刚性平移、二次项和三次余项在同一盒上消去。[位移合成](../output/StressTensor/Ward/Balance.lean)恢复原题一般速度，对散度没有限制。
* [零增益约定](../output/StressTensor/Ward/TraceContact.lean)的 `trace_convention` 给同一插入的 $T^{(0)}(H;f)=T(H;f)-(\Delta/3)\,\mathcal C(\mathrm{tr}\,H;f)$，对全部紧支对称矩阵窗线性，对每个紧支标量窗给 $T^{(0)}(\rho I;f)=-\Delta\,\mathcal C(\rho;f)$。`ward_iff_translation` 证明它的纯位移律与题面 Ward 律等价。`zeroGain_limit` 给出实际格点读数加磁接触修正后的极限。

## 可复用引理

* [转移](../output/StressTensor/Ward/Projection.lean)的 `ward_of_projection` 假设零增益插入线性、纯位移响应、每个局部标量窗下的迹等于负的磁接触、无迹投影等于实际插入。这样就得到完整的 `HasWardIdentity`。若已知同一原格读数收敛，`ward_of_traceless_limit` 只需另证零增益插入在无迹矩阵窗上的极限。这里使用[逐槽积分线性](../output/StressTensor/Ward/Contact.lean)和[应变的迹与紧支性](../output/StressTensor/Ward/Test.lean)。
* [伸缩](../output/StressTensor/Ward/Dilation.lean)的 `centered_zoom_preserving` 直接从 `IsMagneticCFTLimit` 证明 $s^\Delta\sigma(b+s(x-b))$ 与原场在强 Schwartz 对偶上同律。借助唯一 CFT 的平移、方差单位换算和场律伸缩，`zero_observed_score` 证明附加固定独立噪声并施加固定观测后，每个中心、每个固定数据处的加权伸缩导数为零。这只消除连续同律路径的得分，用到极限插入时仍需比较。
* [位移](../output/StressTensor/Ward/Displacement.lean)的 `source_limit` 从 `IsFieldLimit` 推出每个实增益 $w$ 的真实原格源沿 $a\to0^+$ 收敛到题面右端（把 $\Delta$ 暂写为 $w$）。[逐格换元](../output/StressTensor/Ward/Spin.lean)精确给出中心差分分部求和。[支配](../output/StressTensor/Ward/Domination.lean)用第一 Griffiths 不等式处理普通混合矩。[差分](../output/StressTensor/Ward/Difference.lean)经 `UniqueCFT.GNS.tendsto_shift_quotient` 复用 OSReconstruction 的 Schwartz 平移导数。只需固定磁窗的矩收敛，不要求 $z(a)$ 有纯幂振幅。
* [高斯平移](../output/StressTensor/Ward/Shift.lean)把有限维变密度导数推广到平方可积连续测试。[Wick 构造](../output/StressTensor/Ward/Wick.lean)按指标子集递推，只消除独立仪器噪声的配对。对每个固定信号恢复原磁积，第一噪声系数正是逐槽位移导数。
* [有限探针](../output/StressTensor/Ward/Probe.lean)和[真实边缘](../output/StressTensor/Ward/Report.lean)把同一有限观测域和邻居层上的信号、速度送回原格期望。[单元](../output/StressTensor/Ward/Cell.lean)的 `Experiment.displacement` 证明全部中心化增量协方差之和在每个正格距等于原格源。`displacement_limit` 允许观测区域、非零强度、分块和 Wick 读数随格距任意变化，区域只须覆盖所有磁窗。
* [近似](../output/StressTensor/Ward/Jet.lean)把实际速度及其增益精确分解为无迹剪切、反对称线性部分、带增益的纯伸缩、刚性平移、二次速度及一次增益、余项。[泰勒公式](../output/StressTensor/Ward/Taylor.lean)和[余量](../output/StressTensor/Ward/Estimate.lean)对每个中心统一给出二次项的反演奇性、速度余量 $O(\|x-z\|^3/a)$ 与振幅余量 $O(\|x-z\|^2)$。两者的距离均按物理格距计量。
* [格点判据](../output/StressTensor/Ward/Criterion.lean)的 `ward_iff_balance` 在 `IsFieldLimit` 和 `HasSmearedLimit` 下把完整 Ward 恒等式化为同一模板与真实原格源的读数差趋于零。`MatchesDisplacement.balance` 保留无迹比较、位移、局部迹接触三项估计。
* [固定网格](../output/StressTensor/Ward/Instrument.lean)的 `averaged_displacement` 按网格偏移均匀平均仍精确给原格源。[共同噪声](../output/StressTensor/Ward/Restriction.lean)的 `restrictNoise_preserving` 给局部窗口投影的乘积高斯律，[条件独立](../output/StressTensor/Ward/Separation.lean)的 `denoise_outside` 在每个固定自旋输入上消去外腿噪声。[真实配对](../output/StressTensor/Ward/Coupling.lean)的 `grid_pairing` 把有限边缘上的协方差转为原格自旋与两份噪声的期望。
* [等变性](../output/StressTensor/Ward/Covariant.lean)的 `fluctuation_covariant` 同时变换两份噪声，保持局部中心化增量。[偏移求和](../output/StressTensor/Ward/Offset.lean)和[外截断](../output/StressTensor/Ward/Cut.lean)分别给整域实验和局域实验的逐站公式。后者在每个外腿避开局域时精确等于 `Contact.affineCut`，原格体积系数为 $s^{-3}$。
* [矩界](../output/StressTensor/Ward/Observed.lean)的 `sample_power` 给任意 $2k$ 阶真实加噪读数矩界，每磁腿只需平方权和有界。证明用[磁易感性行和](../output/StressTensor/Ward/Sparse.lean)、[Wick 递推](../output/StressTensor/Ward/Polynomial.lean)、[多项式估计](../output/StressTensor/Ward/Bound.lean)。[逐腿替换](../output/StressTensor/Ward/Error.lean)的 `sample_error` 控制近似探针的二阶误差。[分块](../output/StressTensor/Ward/Resolution.lean)的 `resolution_budget` 允许整块删去跨越掩膜边界的点。
* [中心覆盖](../output/StressTensor/Ward/Cover.lean)的 `averaged_all` 包括刚好落在观测盒外的中心。[逐壳删腿](../output/StressTensor/Ward/DifferenceBound.lean)的 `removal` 在任意中心给出物理半径 $an$ 的 $9/4$ 次方上界，用于两项高阶速度的误差求和。

## 复查

从本单元 `output/` 经 `./check StressTensor/Ward/Main.lean`、`./check StressTensor/Ward/Verify.lean` 核对。使用相邻分支已编对象，包括 `Affine`、`Primary`、`Mirror`、`Contact`、`Unit`，以及同一单元的 `Ward.Quadratic` 和 `Ward.Remainder`。[公理清单](../output/StressTensor/Ward/Verify.lean)中的 13 条声明均只依赖 `propext`、`Classical.choice`、`Quot.sound`。本页报告 Lean 严格增量检查，完整主命题与独立内核核验由总入口另行检查。
