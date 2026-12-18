# 双镜剪切、磁对融合与球壳矩阵元

[主入口](../output/StressTensor/Shear/Main.lean) · [融合](../output/StressTensor/Shear/Fusion/Main.lean) · [多点配对](../output/StressTensor/Shear/Matrix/Triple.lean) · [正锥接续](cone.md)

## 双镜谱

`StressTensor.Shear.exclusion hμ hcf` 将 [酉性界](../output/StressTensor/Unitarity/Main.lean) 接入磁场极限 `hμ` 与共形性 `hcf`。双镜的定义见 [Sector](../output/StressTensor/Shear/Sector.lean)。[Spectrum](../output/StressTensor/Shear/Spectrum.lean) 用 `UniqueCFT.Radial` 的紧算子、自伴半群和有限低谱，证明整个扇区在三阶以下的投影为零。`strict_remainder` 给出同一 $\delta>0$，对所有实时间 $t\geq 0$ 和扇区内所有 $x$，有

$$
\|S_t x-e^{-3t}\Pi_3 x\|\leq e^{-(3+\delta)t}\|x\|.
$$

`scaled_limit` 给三阶强极限。[Exterior](../output/StressTensor/Shear/Exterior.lean) 将球面读数接到实际外部条件期望。[CubeLine](../output/StressTensor/Shear/CubeLine.lean) 以 `Simple` 和非零三阶方向为输入，给出正框与斜框上对所有外宽度共用的拟合系数。单位方向像的范数介于 $(2R)^{-3}$ 和 $R^{-3}$ 之间。两框的 [Tilt](../output/StressTensor/Shear/Tilt.lean) 与 [Turn](../output/StressTensor/Shear/Turn.lean) 也供等号分支使用。

## 磁对融合

* [Record](../output/StressTensor/Shear/Fusion/Record.lean) 从逐点收缩正窗、单磁槽的壳律及实际磁族给出球面 `PairFrame`，含平移伸缩、旋转反射、翻号偶与反足点交换对称。此步仅使用磁槽。
* [Detect](../output/StressTensor/Shear/Detect/Native.lean) 给出分离 Ward 读数对原生剪切及斜向磁对差的非零检验。`Shear.Fusion.detected` 可在微观应力极限之前调用，所需输入为 `Native.Response`、`Lower.Reads`、实际磁场见证和方差单位下的磁场族。
* [Calibration](../output/StressTensor/Shear/Fusion/Calibration.lean) 保留物理定标系数的符号与极化因子。`magnetic_fusion` 另用三阶重数上界 `Simple`，得到所有中心、分离壳半径、单位正交方向共用的非零系数与 `Joint.ShellFusion`。`fusion` 再从 [Joint](../output/StressTensor/Joint/Fusion.lean) 的 `Coherent`、`Represents` 将同一系数传给任意数量的分离背景槽。上述引理均不使用目标应力三点式。

## 球壳矩阵元

* [Spin](../output/StressTensor/Shear/Matrix/Spin.lean) 从单磁点正窗提取单位半径球态 `m = Element.unit V τ`，其中 `τ = (Joint.probeScale μ₀ p)⁻¹`。`MagneticProbes.mode` 与 `reflect` 给维数 $\Delta$ 和反射不变性。`point_pair` 对任意欧氏半径 $r$ 的外部测试把分离点 `Element.point` 与 $\tau V(z,r/4)$ 的配对等同。磁球态非零见 [RadialAnalytic.Probe](../output/StressTensor/RadialAnalytic/Probe.lean)。
* [Basic](../output/StressTensor/Shear/Matrix/Basic.lean)、[Cut](../output/StressTensor/Shear/Matrix/Cut.lean)、[Representation](../output/StressTensor/Shear/Matrix/Representation.lean) 和 [Continuous](../output/StressTensor/Shear/Matrix/Continuous.lean) 定义并控制 `Element.matrix hμ hcf.1 x y m`。内端为 $r^{-3}$ 乘平移伸缩后的三阶球态，外端为 $R^3$ 乘同一操作后的三阶球态。半径独立性由固定外部读数上的逐个替换得到。磁点按有限集求积，结论在相异且避开原点的点列上解释。`symmetric` 对任意列表置换成立。
* [Vacuum](../output/StressTensor/Shear/Matrix/Vacuum.lean) 由 $\Delta<1$ 排除磁态的低阶父模，并用 `UniqueCFT.Radial.scalar_two` 确定球面二点态在真空上的配对为 $\|m\|^2 |u|^{-2\Delta}$。[Scale](../output/StressTensor/Shear/Matrix/Scale.lean) 给同一态的伸缩与反射公式。
* [Single](../output/StressTensor/Shear/Matrix/Single.lean)、[Collision](../output/StressTensor/Shear/Matrix/Collision.lean)、[Triple](../output/StressTensor/Shear/Matrix/Triple.lean) 分别把移动一点、两点碰撞及另带一枚可移动远点的碰撞化成连续线性或双线性配对。两点态固定在半径四的球面，碰撞时间为 $-\log(4r/b)$。以真空代替两点态恰好删去这两个磁槽。任意背景点可以保留。接续见 [Separation](../output/StressTensor/Separation/) 与 [Color](../output/StressTensor/Color/Probe.lean)。

## 复核

在本单元 `output/` 运行 `./check StressTensor/Shear/Verify.lean` 和 `./check StressTensor/Shear/Matrix/Verify.lean`。本分支 45 个模块已逐文件严格编译，另一个分支负责的 `Shear/Detect` 由融合链导入。2026-12-17 03:53 UTC 检查的两组共 30 条声明均只依赖 `propext`、`Classical.choice`、`Quot.sound`。本分支没有执行正式 Comparator 或内核重放。强版存在性还需主端接通原生响应、Ward 读数、三阶重数与微观收敛等输入。
