# 局部仿射分数

Lacia 维护 `output/StressTensor/Local/` 顶层模块。以私仓 v2 题面为准。增量检查在本单元 `output/` 运行 `./check StressTensor/Local/Audit.lean`。截至 2026-12-17 04:07 UTC，审计列出的 27 项声明均仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

## 直接入口

* [Outer](../output/StressTensor/Local/Outer.lean) 的 `Local.stage_moments h d hd` 给出任一整数截断的 `Native.Cut.Stage` 在 `Bump.φ 1` 的全部实 Fourier 值。输入是题面的 `IsMagneticCFTLimit` 及 `hd : ∃ L : ℕ, d.M = (L:ℝ)`。`common_moments` 适用于支在内八分之一立方的其他探针。`transfer_moments` 使相同物理宽度和截断的不同整数网格序列共享极限。
* [Detector](../output/StressTensor/Local/Detector.lean) 的 `Local.magnetic_limit` 适用任意磁阶和任意收敛的原格中心。磁腿可彼此重叠。各磁窗支撑须与固定截断的应力观测盒分开。`cosine_limit` 处理外磁余弦，[Sine](../output/StressTensor/Local/Sine.lean) 在每个正网距给出精确的正弦零值。固定网格指标用 `Embedding.score`，已接 [Embedding.Main](../output/StressTensor/Local/Embedding/Main.lean) 中对整窗求和的 `magnetic_common`、`magnetic_X` 与 `cosine_common`。
* [Column](../output/StressTensor/Local/Column.lean) 的 `Local.column_le` 直接控制升精度列与任意外部有号读数的配对。输入旧报告屏蔽界、新报告分数二阶界、实际区域赔率比及强度单调性。具体几何、强度与掩膜见 [Activate](../output/StressTensor/Local/Activate/Column.lean)。
* [Parallel](../output/StressTensor/Local/Parallel.lean) 的 `parallel_limit` 比较两个不同空间上的读数。[RigidSchedule](../output/StressTensor/Local/RigidSchedule.lean) 把跨旋转密度、磁传感器的余弦比较接入共同高斯空间。[RigidReading](../output/StressTensor/Local/RigidReading.lean) 把两套报告的读数差归结为单模差趋零。[RigidWave](../output/StressTensor/Local/RigidWave.lean) 将新侧单模投影到反射后的传感器，同时给其纯噪声分数界。

## 证明路线

有限自旋边缘取含一圈邻点的真实状态。[Score](../output/StressTensor/Local/Score.lean)、[Integral](../output/StressTensor/Local/Integral.lean) 和 [Cell](../output/StressTensor/Local/Cell.lean) 在观测真律上计算模型分数并恢复位移导数。使用 [Exchange](../output/StressTensor/Local/Exchange.lean) 对任意两组优先次序求和。[Precision](../output/StressTensor/Local/Precision.lean)、[Rotate](../output/StressTensor/Local/Rotate.lean) 以正交分拆实现精度提升，[Exterior](../output/StressTensor/Local/Exterior.lean) 只向远侧测试收取一阶绝对矩。

固定相对格宽的证明使用 [Weak](../output/StressTensor/Local/Weak.lean) 的弱收敛判据。记真报告密度为 p，真实掩膜密度乘外磁 Wick 测试后的有号分子为 q。先在一张固定网格上以 Bq/(Bp+|q|) 近似 q/p。其带权误差由二次范数中的 q²/p 控制。[Harmonic](../output/StressTensor/Local/Harmonic.lean) 和 [Fit](../output/StressTensor/Local/Fit.lean) 经两次 Stone–Weierstrass 逼近得到全空间一致有界的有限谐波。再用未微分密度在每对网格共同白噪声参照下的强收敛转移。分数仅需纯噪声及真报告两项二阶界。对各谐波由 [Physical](../output/StressTensor/Local/Physical.lean)、[Frequency](../output/StressTensor/Local/Frequency.lean) 投影到实际探测器，内支撑平滑逼近后使用磁场弱极限和一阶分部求和。该路线避免逐阶证明微分磁矩核的强收敛。

独立分工保留在各子目录。Grid 负责实空间嵌入与未微分密度，Support 负责物理频率逼近和分数界，Fourier 负责单模识别，Remote 负责外磁观测还原与任意阶 Wick 比较，Embedding 负责标签和窗口，Screen 与 Activate 负责屏蔽及真实升精度列。旋转读取使用 Rotated、RotatedMode、RotatedSensor 和 RotatedWindow。

## 边界

固定相对宽度的极限并未单独完成去噪、换网格误差或原格应力主命题。带应力与磁窗碰撞的 Ward 位移另由双报告和接触分支处理。全局核验由主端统筹。
