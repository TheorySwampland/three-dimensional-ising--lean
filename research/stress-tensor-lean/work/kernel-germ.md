# 三维局部记录的投影极限

## 接口

[KernelGerm.limit](../output/StressTensor/KernelGerm/Main.lean) 在同一磁场耦合上比较真实格点记录空间与开域局部磁场的 $L^2$ 投影。目标为 `GermLimit`，因此作用在随格距强收敛的任意向量上。入口不要求记录本身是体积固定的盒子。内立方与向无穷截断的外部区域按 [Kernel.Geometry](../output/StressTensor/Kernel/Geometry.lean)、[Kernel.Sensor](../output/StressTensor/Kernel/Sensor.lean) 分别验证。

[几何假设](../output/StressTensor/KernelGerm/Basic.lean) 为开域 $U,W$ 互离、两者合起来生成整个磁场 $L^2$、记录最终覆盖 $U$ 的任意紧子集，以及可选取任意精度的放大区域。这里的放大要求给定任意与 $U$ 正交的向量 $y$，可以在某个 $V\supset U$ 内测量屏蔽记录与 $W$ 紧支测试的环带报告，同时 $\|P_Vy\|_2$ 任意小。真正的立方实例使用光滑测试去除边界、缩放与平移的强连续性、原格观测估计。

## 证明

* [恢复](../output/StressTensor/KernelGerm/Recovery.lean) 先逼近给定磁场读数为有限个紧支磁窗的有界连续柱函数。每次逼近只要求一份固定紧支集最终落入记录，外部的无穷远截断无须给定速度。
* [弱极限](../output/StressTensor/KernelGerm/Weak.lean) 对与 $U$ 正交的有界输入 $x$ 取格点条件期望，若其沿某子列对磁场弱收敛到 $y$，由恢复性及投影自伴性知 $P_Uy=0$。有限记录投影有真正的单位有界格点代表 $F_n$。
* [局部事件](../output/StressTensor/KernelGerm/Event.lean) 可以用同一记录上的有界代表 $B_n$ 实现。对于固定远端柱测试 $G_n$，取更细子列使 $B_n$ 和 $G_n$ 都几乎处处收敛。微观代表 $F_n$ 仍只需对嵌入的磁场弱收敛。
* [有号似然](../output/StressTensor/KernelGerm/Likelihood.lean) 对任意 $V$ 内环带报告，固定高斯测试值 $u$ 后，[局部配对](../output/StressTensor/KernelGerm/Report.lean) 的磁场因子为 $1_s K(X,u)$。故与 $y$ 的配对等于与 $P_Vy$ 的配对，绝对值不超过 $E[|P_Vy| K(X,u)]$。这个上盖的高斯积分不超过 $\|P_V y\|_2$。把有限格点似然超过上盖的正部用噪声密度控制，复用 `LikelihoodLimit.abs_integral_zero`，避免假定高斯包络一致可积。
* [测量比较](../output/StressTensor/KernelGerm/Screen.lean) 把上界传到 $E[F_n B_n G_n]$。先压低放大区域中的投影范数，再选取报告精度，得极限配对为零。最后以远端柱函数稠密性与两侧矩形事件决定性消去 $y$。

## 恢复

工作目录为 `output/`，使用共享的 `./check StressTensor/KernelGerm/<name>.lean`。按 Basic、Recovery、Likelihood、Weak、Event、Report、Screen、Test、Main 顺序检查。依赖本单元的 KernelScale.Basic、KernelScale.Normalized 和 Kernel.Cylinder。已有强核相关证明在原私仓的 `UniqueCFT.Lattice.Transfer` 和 `UniqueCFT.Entropy.Kosaki`。两份公开仓索引中的 Ising、不等式与反射正性工程未提供这里所需的三维耦合接口，直接复用私仓里与题面共用记号的既有定理。

## 核验

九个证明模块均已通过 `./check`。另以 [Verify](../output/StressTensor/KernelGerm/Verify.lean) 核实七个关键声明，含 `StressTensor.KernelGerm.limit`，所用公理均仅 `propext`、`Classical.choice` 和 `Quot.sound`。完整内外端实例由 [Kernel.cubic](../output/StressTensor/Kernel/Main.lean) 负责。

## 两面镜反射下的奇偶选择

[ParityBridge.Main](../output/StressTensor/ParityBridge/Main.lean) 汇合两条独立推论。

* [Selection](../output/StressTensor/ParityBridge/Selection.lean) 的 `parity_of_nonzero` 对实际磁场律的夹层读数做翻号与镜射换元。四种颜色依次按 `Cone.weight` 编号，非零矩的四个出现次数模二只能为 $(0,1,1,0)$ 或 $(1,0,0,1)$。第四行的整体负号已按 [Cone.Test](../output/StressTensor/Cone/Test.lean) 保留。附加四个各一色的窗使两种模式互换。
* [Fourier](../output/StressTensor/ParityBridge/Fourier.lean) 的 `fourier_zero` 从 `Separation.Symmetric`、`Separation.separated`、每色计数为偶数及开象限轨道互离推出带四通道权的磁矩展开为零。核心是 [Fold](../output/StressTensor/ParityBridge/Fold.lean) 的 `fold_pair`，把两个同色读数精确化为四个轨道配对之和。这个步骤未证明输入的分离矩假设。

[Vacuum](../output/StressTensor/ParityBridge/Vacuum.lean) 从既有 `UniqueCFT.Radial.lowModes` 得径向半群强极限存在，再以 `fixed_constant` 和均值保持确认该极限为真空投影。[Cluster](../output/StressTensor/ParityBridge/Cluster.lean) 将任意有界半径内记录和避开原点的外记录平移到单位球面，应用两侧的 Markov 分离性得到尺度聚类。两记录只要求平方可积和相应局部域的几乎处处强可测性。

[Existence](../output/StressTensor/ParityBridge/Existence.lean) 的 `eventual_nonzero_sandwich` 将上述极限与 [Color.Align](../output/StressTensor/Color/Align.lean) 接起来。任意两个非零最低态在所有充分大时间上，均有一组互离的开环带正象限探针使各色计数为偶且夹层矩非零。附加四色窗以改变奇偶模式的正真空均值来自 Color 单元。

## 平滑轨道和

以下接口位于 `StressTensor.Cone` 命名空间。

* [WindowBase](../output/StressTensor/ParityBridge/WindowBase.lean) 和 [Margin](../output/StressTensor/ParityBridge/Margin.lean) 将紧支正象限探针送入具有统一正轨道间距的 `Window`，并给出双镜正间距、全局界和单对间距。
* [Window](../output/StressTensor/ParityBridge/Window.lean) 的 `Window.change` 给出任意有限串缩放、第三轴反射与前两轴互换后平滑轨道和的精确变换。在时间 $s$ 下，观察半径与平滑宽度同乘 $k=\exp(-s)$，空间权重变为 $k^{-3}\exp(-2s\Delta)f(k^{-1}x)$。[Invariant](../output/StressTensor/ParityBridge/Invariant.lean) 的 `smoothSum_invariant` 分别证明其翻号和前两镜不变性。
* [Moment](../output/StressTensor/ParityBridge/Moment.lean) 由磁场平移不变性控制任意可测中心处平滑读数的绝对矩。[Fubini](../output/StressTensor/ParityBridge/Fubini.lean) 的 `integral_smoothSum` 和 `integrable_smooth_branch` 对固定正宽度、任意有限多窗和几乎处处有界的可测乘子完成积分换序。中心可重合，未从此断言去除平滑时的极限。

在 `output/` 下以 `./check StressTensor/ParityBridge/<name>.lean` 逐项复核。第一组顺序为 Basic、Character、Selection、Fold、Fourier、Main、Localization、Vacuum、Cluster、Sandwich、Existence、Verify。第二组为 WindowBase、WindowTurn、WindowScale、Window、Margin、Invariant、Moment、Branch、Fubini、WindowVerify。交叉依赖为本单元的 Cone、Color、Detect、Separation、Route.Polynomial.Regular.Basic 及 Orbit.Seed，须按各文件 import 顺序构建。[Verify](../output/StressTensor/ParityBridge/Verify.lean) 和 [WindowVerify](../output/StressTensor/ParityBridge/WindowVerify.lean) 已检查 23 个声明，均仅有 `propext`、`Classical.choice`、`Quot.sound`。本分支未运行全仓构建或正式 Comparator。

## 固定比例网格与移动掩膜

[Local.Embedding.Fixed](../output/StressTensor/Local/Embedding/Fixed.lean) 是固定比例粗网格的直接入口。`fixed h hω ρ A f hi hf ho` 对任意有限磁阶给出 `∃ F, Probe.Coarse.Fixed (Affine.X ν z ρ f A) ω F`。它需要磁场 CFT 见证、$\omega<1$、应力窗支撑范数小于 $1/8$、磁窗紧支且支撑范数大于 $1/2$。磁窗可彼此重叠。`fixed_multiple` 允许给出随物理比例变化的正奇倍数。

* [Mask](../output/StressTensor/Local/Embedding/Mask.lean) 用旋转网格的恒等方向，将所有正整数格宽的完整标签与 `box M` 等价重标，携带每个优先顺序的全部可见坐标。[Center](../output/StressTensor/Local/Embedding/Center.lean) 把 `Local.Detector` 给出的任意掩膜极限传给均匀优先次序平均，再减去同一无限体积状态中的期望。无磁腿情形即给均值极限。
* [Window](../output/StressTensor/Local/Embedding/Window.lean) 固定正比值 $s/R\to\delta$，交错任意两条趋近相同物理中心的列，证明中心极限无关选列。再用 [Lower.Window.Grid](../output/StressTensor/Lower/Window/Grid.lean) 的 `Along.integral`。这里允许真实半径为实数，整数格宽可以重复。[Cut](../output/StressTensor/Local/Embedding/Cut.lean) 将 $R^{-3}$ 归一化转换为实际的 $s^{-3}$。[Main](../output/StressTensor/Local/Embedding/Main.lean) 的 `magnetic_common` 和 `cosine_common` 对固定正比例和整数截断给出所有列共用的极限。
* [Scale](../output/StressTensor/Local/Embedding/Scale.lean) 与 [Extract](../output/StressTensor/Local/Embedding/Extract.lean) 对固定 $h>0$、真实奇宽 $s=\mathrm{oddWidth}(h/a)$ 及物理盒 $D=\mathrm{box}\lfloor C/a\rfloor$，在 $C/h<M$ 时把 $D$ 放入 `Grid.Box s M`。同一子列上，待揭晓标签与前驱掩膜恒定，网格偏置收敛。[Along](../output/StressTensor/Local/Embedding/Along.lean) 将实际可见掩膜直接送入 `Grid.StableAlong`，允许先后两次揭晓使用同一极限域。
* [Probe](../output/StressTensor/Local/Embedding/Probe.lean) 的 `tendsto_double` 对任意磁窗给出两个互补噪声通道合成后嵌入固定 $L^2$ 的强收敛。它允许磁窗碰到掩膜边界，仅需观测域和实际可见域满足 `Grid.StableAlong`。下游应用见 [Primary.Rotation.Fixed](../output/StressTensor/Primary/Rotation/Fixed.lean)。

增量复核使用 `./check StressTensor/Local/Embedding/<name>.lean`。顺序为 Mask、Scale、Moving、Extract、Along、Strong、Probe、Window、Center、Cut、Main、Fixed、Verify。Center 在 Local.Detector 后编，Main 还用 Local.Bare，Fixed 还用 Probe.Coarse.Cover。[Verify](../output/StressTensor/Local/Embedding/Verify.lean) 的 19 项检查只含三项基础公理。固定比例极限还需经仿射尺度比较和定标论证才能给出最终应力张量。
