# 磁场记录、磁窗检测与归一化

[入口](../ENTRY.md) · [源码](../output/StressTensor/KernelScale/) · [公理检查](../output/StressTensor/KernelScale/Verify.lean)

## 结论

对给定临界场律，记 `space μ V` 为实 $L^2(μ)$ 中关于区域 $V$ 的场读数可测的闭子空间。区域由测试函数的闭支撑限定。这里 `Point 2` 自带的范数是三坐标的最大值，`Metric.ball c m` 表示开立方。欧氏球使用的 `radius` 不参与下述几何判定。

* [Main](../output/StressTensor/KernelScale/Main.lean) 仅假设 `IsScaleCovariant μ Δ`，由 [Projection](../output/StressTensor/KernelScale/Projection.lean) 的伸缩共轭得出任意正半径内外立方的投影强连续。内侧取大于目标的全部半径，外侧取小于目标的全部正半径，分别得到同一个极限区域的可测空间。
* [Center](../output/StressTensor/KernelScale/Center.lean) 使用 `IsSubsequentialScalingLimit ν p a μ` 提供平移不变性，允许半径、中心和待投向量沿任意同一滤子同时移动。[Physical](../output/StressTensor/KernelScale/Physical.lean) 的 `physical_ball`、`physical_exterior` 直接接受 v2 题面 `IsMagneticCFTLimit`。
* [Face](../output/StressTensor/KernelScale/Face.lean) 把任一坐标平面移到零时面，拉回支持不扩大的测试函数逼近。[Removal](../output/StressTensor/KernelScale/Removal.lean) 给出区域内移除六个面后闭记录不变。特别是内外开立方的并生成整个 $L^2$。这一步对于探针归一化的子列极限不要求尺度协变。
* [Rectangles](../output/StressTensor/KernelScale/Rectangles.lean) 的 `projection_bound` 把本质一致界传给投影。`eq_zero_of_rectangles` 由内外两端任意矩形事件上的积分为零判定向量为零，允许两端相关。
* [Normalized](../output/StressTensor/KernelScale/Normalized.lean) 给出 `normalized_limit`。若区域内目标向量可在原格强恢复，且每个绝对值不超过一的正交残差的投影在任意子列上的弱极限为零，就得到 `GermLimit`。其中有界残差条件由 [KernelGerm 分支](../output/StressTensor/KernelGerm/) 另证。
* [Unit](../output/StressTensor/KernelScale/Unit.lean) 的 `realization_in_probe h p` 在选择格距前固定正系数 $c$，给出 $z(a)\operatorname{normalization}(ν,p,a)\to c^{-1}$，并使任一趋零列的某条子列在 $cσ$ 的场律上具有 `Transfer.Realization`。等距同构 `change` 令读数 $u$ 变成 $ω↦u(c^{-1}ω)$，通过 `change_projection` 与任一区域投影交换，通过 `change_germ` 换回原场律。
* [Squeeze](../output/StressTensor/KernelScale/Squeeze.lean) 和 [Moving](../output/StressTensor/KernelScale/Moving.lean) 用两侧固定半径的壳投影夹住移动半径。输入 [Kernel.Cubic](../output/StressTensor/Kernel/Transfer.lean) 的固定半径结论，得到 `moving_shell`、`moving_layers`、`moving_rim_limit`。实半径列只需收敛，格点壳层可以反复向内外移动。
* [Translate](../output/StressTensor/KernelScale/Translate.lean) 证明平移保持有限自旋读数间的 $L^2$ 距离，并给出条件预测的逐点平移等式 `shift_recordPrediction`。[Joint](../output/StressTensor/KernelScale/Joint.lean) 给出任意正实格距的平移等式与磁窗平移误差的均方收敛。[Motion](../output/StressTensor/KernelScale/Motion.lean) 的 `shift_limit` 将原有耦合上的任意有限自旋读数强收敛传给物理位移收敛的平移列。[Prediction](../output/StressTensor/KernelScale/Prediction.lean) 的 `shift_prediction_limit` 直接把带任意逐项归一化的原点壳预测送到移动格点中心，允许同时改变半径。
* [CubeLift](../output/StressTensor/KernelScale/CubeLift.lean) 用有限格点柱函数保持距离和极限场柱函数的稠密性，把立方对称传给同一耦合上的强极限。[Permute](../output/StressTensor/KernelScale/Permute.lean) 给出任意格点中心的一圈应力与条件预测的逐点变换。[Cube](../output/StressTensor/KernelScale/Cube.lean) 的 `AtPolarization.relabel` 把单偏振极限传给每个坐标置换，中心与极限场都用逆置换拉回。该结论不要求探针具有立方对称性。

## 磁场单位

给定 v2 见证 `h : IsMagneticCFTLimit ν z μ R Δ` 和任意方差探针 `p`，令 $s$ 为 `Joint.probeScale μ p`，即用原场律计算的探针标准差。[Probe.Law](../output/StressTensor/Probe/Law.lean) 给出 $s>0$、$Δ>0$、$z(a)\operatorname{normalization}(ν,p,a)\to s$。定义 `Probe.law μ p` 为 $ω↦s^{-1}ω$ 的像律，证明全格距极限、共形场与幂律双点系数 $s^{-2}$。任意同一探针下的全极限律都与该律相等。

[Probe.Main](../output/StressTensor/Probe/Main.lean) 中 `Probe.exists_family h p` 和 `Probe.exists_probe h` 分别保留和量化探针。`Probe.baseline h p` 同时给出场律、磁点代表、`Lower.Magnetic`、正性、各点外壳律，以及任意保持该磁点代表的壳数据的 `Joint.PairTest`。磁点代表在每个正半径处唯一。

## 球面态检测

[Detect.Main](../output/StressTensor/Detect/Main.lean) 的 `StressTensor.Cone.detect_inside hμ hn` 与 `detect_outside hμ hn` 分别在欧氏单位球的开内侧和开外侧检测任意非零 `UniqueCFT.Radial.Space μ` 向量。这里只需 `hμ : IsSubsequentialScalingLimit ν p a μ` 和向量非零。检测单项式取四个折叠通道，所有实磁窗非负、紧支、位于开第一象限且闭支撑两两不交。允许常数对应的空积。

1. [Power](../output/StressTensor/Detect/Power.lean) 使用局域幂读数确定性，从非零向量提取非正交的紧支实磁窗幂。先由 `erase_coordinate` 去掉两面镜，仍在原区域取测试函数。
2. [Frame](../output/StressTensor/Detect/Frame.lean) 把第三轴选作时间轴并平移到正半空间。[Partition](../output/StressTensor/Detect/Partition.lean) 把幂读数逼近为严格时间有序的非负磁窗积的有限线性组合，保留每个窗所在的闭球，确保它只在一个象限内。上游的 Wick 估计控制删除碰撞配置带来的误差。
3. [Fold](../output/StressTensor/Detect/Fold.lean) 用 `unfold_reading` 给出准确逆变换。两面镜都固定第三轴，所以把各窗分别翻到开第一象限仍保持支撑分离。

## 定标窗口

[Probe.Detection.Main](../output/StressTensor/Probe/Detection/Main.lean) 的 `Probe.detector hcf P V hm hr j` 只要求原生响应满足分离的 `Lower.Reads`，适用于 `Unit.Channel` 的键差和面元两种偏振。在球半径 $1/2$ 上用 `Lower.detect_vector` 得到两枚磁窗，把两窗一同沿倾斜平面反射，键差对这两窗的读数为原面元读数的两倍。两枚磁窗的完整支撑都在欧氏单位球外，故最大范数大于 $1/2$。半径 $1/4$ 的立方壳读数在这些窗上与球面读数相等。利用平移强连续性，可在最大范数小于 $1/8$ 的区域选取质量为一的非负光滑平均权，保持积分非零。

`Probe.positive_detector` 还保证两枚磁窗非负且闭支撑分离。`Probe.detect_window` 直接给出积分非零的存在式。使用原格读数时，[Probe.Detection.Basic](../output/StressTensor/Probe/Detection/Basic.lean) 的 `Detector.value_eq` 把积分写成球外磁对与立方壳应力的内积，供 `Probe.Raw` 对接 `Unit.Cell.Witness`。这里只确定读数非零，定标单位的符号由后续步骤确定。

## 复用

* [UniqueCFT.Radial.Strong](../../unique-cft-lean/output/UniqueCFT/Conformal/Radial/Strong.lean) 与 [Affine](../../unique-cft-lean/output/UniqueCFT/Conformal/Radial/Affine.lean) 提供场的强连续作用。[RigidLaw](../../unique-cft-lean/output/UniqueCFT/Field/Coupling/RigidLaw.lean)、[PlaneRemovalCylinder](../../unique-cft-lean/output/UniqueCFT/Field/PlaneRemovalCylinder.lean) 提供换轴与平面消去。
* [GermRegion](../../unique-cft-lean/output/UniqueCFT/Entropy/Kosaki/GermRegion.lean) 以弱极限局域化和下界恢复推出强极限。[Realization](../../unique-cft-lean/output/UniqueCFT/Lattice/Transfer/Realization.lean)、[TestChange](../../unique-cft-lean/output/UniqueCFT/Limit/TestChange.lean) 负责与任意磁单位连接。
* [Ordered.Tilt](../../unique-cft-lean/output/UniqueCFT/Field/Ordered/Tilt.lean)、[Partition](../../unique-cft-lean/output/UniqueCFT/Field/Ordered/Partition.lean) 和 [Difference](../../unique-cft-lean/output/UniqueCFT/Field/Ordered/Difference.lean) 给出幂读数判零及去碰撞逼近。[Lift.Test](../../unique-cft-lean/output/UniqueCFT/Lattice/Report/Lift/Test.lean) 和 [Transfer.Cylinder](../../unique-cft-lean/output/UniqueCFT/Lattice/Transfer/Cylinder.lean) 提供移动参数和磁窗耦合。
* 两份本地 `REPOSITORY.yaml` 所列的 OS 重建、反射正性及 Ising 模型项目已核对适用方向。本分支所需闭子空间和规范化接口在私仓已具备相同类型的上游，未引入额外外部依赖。

## 核验

在本单元 `output/` 依次以 `./check StressTensor/<目录>/<模块>.lean` 增量核验。下列模块均已通过严格单文件检查。

* `KernelScale` 的顺序为 `Basic`、`Projection`、`Main`、`Center`、`Face`、`Removal`、`Rectangles`、`Normalized`、`Unit`、`Physical`、`Squeeze`、`Moving`、`Translate`、`Joint`、`Motion`、`Prediction`、`Polarization`、`CubeLift`、`Permute`、`Cube`。`Moving` 需已有 `Kernel.Transfer`，平移部分需已有 `Mirror.Equivariance`、`Kernel.Lift` 和 `Kernel.Layer`，置换部分需已有 `Joint.Data` 和 `Unit.Reconstruction`。
* `Detect` 的顺序为 `Fold`、`Partition`、`Power`、`Frame`、`Main`，需已有 `Cone.Test`、`Orbit.Basic` 和 `KernelScale.Face`。
* `Probe` 的顺序为 `Law`、`Main`，需已有 `Joint.Spin`、`Lower.Magnetic`、`KernelScale.Unit` 和 `Joint.Probe`。运行 `./check StressTensor/Probe/Verify.lean -M6144` 核查 [Probe.Verify](../output/StressTensor/Probe/Verify.lean) 的 17 条声明。
* `Probe/Detection` 的顺序为 `Basic`、`Point`、`Main`，需已有 `Lower.Window.Integral`、`Unit.Channel`、`Shear.Detect.Native` 和 `Native.Reading`。运行 `./check StressTensor/Probe/Detection/Verify.lean -M6144` 核查 10 条声明。
* 分别运行 `./check StressTensor/KernelScale/Verify.lean -M6144` 和 `./check StressTensor/Detect/Verify.lean -M6144`。[KernelScale.Verify](../output/StressTensor/KernelScale/Verify.lean) 的 42 条及 [Detect.Verify](../output/StressTensor/Detect/Verify.lean) 的 8 条声明均只列出 `propext`、`Classical.choice`、`Quot.sound`。

上述结果是 v2 强版构造的输入。球面态检测无需最低态谱条件，本分支尚不独立给出应力张量或剪切标度。
