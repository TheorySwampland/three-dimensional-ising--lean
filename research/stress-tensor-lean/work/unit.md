# 固定剪切定标

[强题面](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/QFTModel/Ising3D/QuantumFieldTheory/StressTensor/Challenge.lean) · [原推导](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261212-ising-trace-ward/unit.md) · [幂宽估计](../output/StressTensor/Unit/Main.lean) · [带号定标](../output/StressTensor/Unit/Calibration.lean) · [双尺度估计](../output/StressTensor/Unit/Coarse.lean)

## 接口

命名空间为 `StressTensor.Unit`。`calibrated_signed` 对给定磁见证的格点极限、两通道共用的变单位 `L`、`Joint.Strong` 和 `Joint.Represents`、仿射读数的立方对称性及两项 `Cell.SignedEstimate`，给出存在的固定带号单位对 `ℓ`。两个分量均非零。核和模板不变，格距沿全部正实数趋零。`CalibratedSigned` 包含 `L → ℓ`、任意移动互离点核、完整预测上界及所有对称无迹测试矩阵的幂误差。`.smeared` 将同一变单位下的任意重叠单次插入极限转到固定单位。取得精确定标的三点式后，[Sign.positive](../output/StressTensor/Sign/Positive.lean) 给出两个分量的严格正性。

[主端组合](../output/StressTensor/Construction/Calibration.lean)在一组共同的壳极限和单元参数上调用这一接口。[观察前提](../output/StressTensor/Construction/Observation.lean)记录了外测的宽度比较和固定比例极限。仍须从原磁场见证推出上游的实际响应、非零读数、谱简性、有限单元估计等前提。不得据此把强主命题或独立核验记为已完成。

## 证明顺序

1. [无迹投影](../output/StressTensor/Unit/Trace.lean)保留 `Native.face` 和 `Native.axial`。利用[坐标交换](../output/StressTensor/Unit/Exchange.lean)、[壳预测线性](../output/StressTensor/Unit/Slot.lean)以及五维分解，[stress_of_representatives](../output/StressTensor/Unit/Representative.lean)从两个代表矩阵的强极限恢复任意实矩阵。若上游的响应 `P` 已满足 `P.W 1 = 0`，直接使用此定理。一般情形用 `strong_traceless`，它对 `P.traceless` 和原磁代表给出 `Joint.Strong`。
2. [真实壳范数](../output/StressTensor/Unit/Strong.lean)将单槽强极限转为所有实半径上的归一化预测范数极限。[Pair](../output/StressTensor/Unit/Pair.lean)在两个格距上重用相同格点，从一个非零齐次自配对证明 $|L_j(bR)|/|L_j(R)|\to 1$。此步不预定符号。[Remote](../output/StressTensor/Unit/Remote.lean)用 `Native.Response.stress_remote` 给出该自配对，固定带号单位后由 `Channel.fixed_lower` 得到 $t^3\|Q_t Z\|_2$ 的正下界。主链只在固定单位后把这个下界交给 [Mirror.cell_scalar](../output/StressTensor/Mirror/Coefficient.lean)。早期 `MirrorFit` 来自磁对增长与单倍率块，避免循环。
3. [窗口比较](../output/StressTensor/Unit/Window.lean)使用[真实格点磁窗](../output/StressTensor/Unit/Magnetic.lean)、平移不变性、单层预测以及内外支持间隔，逐格求和的 $O(R^3)$ 被外预测误差中的 $R^{-3}$ 抵消。[Cell.Witness](../output/StressTensor/Unit/Witness.lean)允许任意磁槽数、重叠的外测和任一符号的非零极限，同一测量识别 $c_R L_R\to-1$ 和原推导 (6) 的下界。
4. [Drift](../output/StressTensor/Unit/Drift.lean)与 [Signed](../output/StressTensor/Unit/Signed.lean)实现原推导 (7) 到 (8)。从 $|c_S-c_R||L_R|\le CR^{-\tau}$ 对每个 $R\le S\le2R$ 成立，先对绝对值的对数应用 [limit_of_double](../../unique-cft-lean/output/UniqueCFT/Analysis/Quadrature/ResidueCauchy.lean)，得到 $|L_R|$ 的正极限，再对带号系数本身求和。结果为 $L_R\to\ell\ne0$ 和 $c_R=-1/\ell+O(R^{-\tau})$。未给磁场极限或 $L_R$ 添加收敛速率假设。
5. [Scale](../output/StressTensor/Unit/Scale.lean) 与 [Transfer](../output/StressTensor/Unit/Transfer.lean)处理任意多个应力槽的单位更换。整矩阵与对角修正的有限展开允许固定极化逐项取极限。单次插入使用真实格点步函数积分恒等式。两者都只需 `ℓ` 非零。[Reconstruction](../output/StressTensor/Unit/Reconstruction.lean) 与 [Projection](../output/StressTensor/Unit/Projection.lean)把两通道预测差转为任意对称矩阵的无迹部分，保留迹接触处理所需的原模板。

## 双尺度截断

Ward 的物理宽度 $h>0$ 先固定，再令 $R\to\infty$。取实际奇数边长 $s=\operatorname{oddWidth}(hR)$，截断倍数 $M=h^{-\omega'}$。下述步骤均已在原格读数上形式化。

1. [Lift](../output/StressTensor/Unit/Lift.lean)对每个正奇数 $s$ 取 $S=s^{1/(1-l)}$，有精确的 `width l S = s`。参考截断为 $M_s=(S/s)^\omega$。[PowerCoefficient](../output/StressTensor/Unit/PowerCoefficient.lean)把线性 `Mirror.Scalar.coeff` 与同一物理外测相配，得参考系数与 $-1/\ell_j$ 的误差为 $O(s^{-\tau})$。
2. [Crop](../output/StressTensor/Unit/Crop.lean)将 `Affine.CropMoment` 在同一外框作两次截断，直接推出 `Affine.Locality.Tail`。[Tail](../output/StressTensor/Unit/Tail.lean)对两个相邻截断的差取线性系数，用支持体积支付 $M^3$，再沿全部实倍率的倍增区间求和。任意 $4\le M\le M_s$ 时，系数变化至多 $O(M^{3-N})$，其中整数 $N>3$。
3. [Cutoff](../output/StressTensor/Unit/Cutoff.lean)仅在实际较小的支集上做壳预测。即使 $s M_s$ 超过了观测半径，仍得到对所有 $t\ge s M$ 一致的界

   $$\|Q_t A_{s,M}-(-1/\ell_j)Q_t Z_j\|_2
     \le C\big((sM/t)^{3+\delta}s^{-3}+(M^{3-N}+s^{-\tau})t^{-3}\big).$$

4. [Coarse](../output/StressTensor/Unit/Coarse.lean)的 `channel_estimate` 给出 `Ratio.ChannelEstimate`。`(side_estimate ...).channel h hw` 允许物理截断指数 $\omega'>0$ 与参考指数 $\omega$ 各自选择。取二重极限用 [Ratio](../output/StressTensor/Unit/Ratio/Main.lean) 和 [Contact.Bridge](../output/StressTensor/Contact/Bridge.lean) 的额外指数条件。

## 实验换标

[Factor](../output/StressTensor/Experiment/Scale/Factor.lean) 在同一个整数距离上比较磁场见证的两项轴向二点极限。对任意 $r>0$ 得

$$\frac{z(a)}{z(a/r)}r^\Delta\longrightarrow 1.$$

倍率也可随格距变化并趋于任意正实数。无需给 $z$ 添加纯幂振幅或误差率。[Spin](../output/StressTensor/Experiment/Scale/Spin.lean) 逐自旋重排格点，得到无噪声磁窗的精确变换。[Main](../output/StressTensor/Experiment/Scale/Main.lean) 的 `raw_dilate` 将格距改为 $a/r$，把平移量取为 $ao$，对应磁测试用 `Lower.Radial.transport`。相乘因子是上述比值的 $m$ 次幂。对 `sweep_dilate`，物理宽度相应改为 $h/r$，倍数改为 $br^{-\omega}$，实际奇数边长和有限格点截断均不变。[Translation](../output/StressTensor/Experiment/Scale/Translation.lean) 从所有有限柱集的概率恒等式推出整个临界自旋律的平移不变性。故 `raw_covariance` 在所有正实格距与任意格点偏移下成立，允许重叠磁窗和非紧支的 Schwartz 测试。

## 检查

从本单元 `output/` 用 `./check StressTensor/Unit/<name>.lean` 或 `./check StressTensor/Experiment/Scale/<name>.lean` 逐模块检查，入口核对工具链并复用已编译依赖。[固定单位检查](../output/StressTensor/Unit/Verify.lean) 的 20 项和[实验换标检查](../output/StressTensor/Experiment/Scale/Verify.lean) 的 10 项均通过，只报告 `propext`、`Classical.choice`、`Quot.sound`。这些结果来自 Lean 模块检查，正式 Comparator 核验另行进行。由 kernel 端负责的 `Unit/Ratio/` 保持独立写入。

两份仓库清单 [QFT](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/REPOSITORY.yaml) 和 [Atlas](https://github.com/ACACIA0047/research-atlas-comparator/blob/main/REPOSITORY.yaml) 已核对。使用本机 mathlib、Ising I、NonzeroQFT 和 UniqueCFT 相关定理及编译对象。未改动冻结输入或现有解答。
