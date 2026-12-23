# 共形观测路线

2026-12-15 10:06 UTC。**共形观测分支已闭合，严格增量检查通过。** 本分支由同一实际场的伸缩协变推出共形协变。全极限存在性、唯一性与最终 Comparator 验证由主会话另行组合。另见 [总交接](HANDOFF.md)、[团队分工](TEAM.md)、[观测估计推导](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261215-unique-cft/work/conformal-observation.md) 与 [屏蔽推导](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261215-unique-cft/work/conformal-screen.md)。

## 总入口

[ObservationBoundPath](../output/UniqueCFT/Conformal/ObservationBoundPath.lean) 已有下述入口。探针 p、子列 a、场 μ 和指数 Δ 任意，K 是这一场的任意分离核代表。结论适用于同一 μ、Δ、K，保留题面的全部阶数。这里没有预设方差极限唯一性、二点系数为一或额外的格点估计。

```lean
import UniqueCFT.Conformal.ObservationBoundPath

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

example (ν : CriticalState) (p : NormalizationTest) (a : ℕ → ℝ)
    (μ : FieldLaw) (Δ : ℝ) (K : CorrelationKernel)
    (h : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ)
    (hK : RepresentsSeparatedMoments μ K) : IsConformallyCovariant Δ K :=
  UniqueCFT.conformal_of_scale_limit (ν := ν) h hs hK
```

[FullPathAudit](../draft/FullPathAudit.lean) 已核验这一调用和八项公理入口，仅依赖 propext、Classical.choice、Quot.sound。该定理结合全极限的伸缩指数、分离核存在性和 [Model.Reduction](../output/UniqueCFT/Model/Reduction.lean) 的 `unique_cft_of_full_conformal`，使最终主线只需为一个探针给出全极限。此页本身不主张全极限已经证明。

[ObservationBoundReduction](../output/UniqueCFT/Conformal/ObservationBoundReduction.lean) 的 `Observation.Spin.conformal_of_path_bounds` 只要求对支撑在欧氏半径 1/8 小球的每枚紧支实测试 f 给 `UniformPathBounds ν p μ Δ f`。[ObservationBoundPath](../output/UniqueCFT/Conformal/ObservationBoundPath.lean) 的 `uniform_path_bounds` 对每个 f 已给出该条件。同文件夹的 `exists_screening` 已从 h、hs、hK 对任意阶 j 证明两号屏蔽，阈值为 M ≥ 512，无外加格点假设。另见 [FullScreenAudit](../draft/FullScreenAudit.lean)。

下游在 `output/` 从 [ObservationBoundPhysical](../output/UniqueCFT/Conformal/ObservationBoundPhysical.lean) 读 `Observation.Spin.conformal_of_report_bounds`。给定临界态 ν、探针 p、真实子列极限 μ、伸缩协变指数 Δ 和分离核 K，只需为支撑在半径 1/8 小球的每枚紧支测试 f 证明 `UniformReportBounds ν p μ Δ f`。这给同一 K 的 `IsConformallyCovariant Δ K`。[ObservationBoundCriterion](../output/UniqueCFT/Conformal/ObservationBoundCriterion.lean) 的 `UniformReportBounds.of_parts` 可分别选择常数与阈值。每个损失 0 < δ < 1/2 和正整数阶 j 都要有统一估计。

给定一个宏观窗口 s，微观实验固定为 `G : AlignedGrid ν p μ Δ f s`、`hg : G.ChartBounds`、`e := hg.report`。在原格上取 4N 的倍数 m，格距 1/m，按全偶格胞读自旋。观测空间同时包含测试截断、五个局部模型及其镜像、三个全域模型、所有掩膜。三参数为零、正负 h，局部再加两个校正参数。样本是一份原自旋与两份独立高斯噪声。量化顺序是先固定 s，再令微观网格趋细。有限 Gibbs 盒半径在每个固定微观网格内部先送到无穷。所有宏观常数必须与格宽、外半径、掩膜和微观网格无关。

## 已核验的汇合

* [ObservationBoundGridLimit](../output/UniqueCFT/Conformal/ObservationBoundGridLimit.lean)、[WardObservationEstimate](../output/UniqueCFT/Conformal/WardObservationEstimate.lean) 及 [ObservationBoundPhysical](../output/UniqueCFT/Conformal/ObservationBoundPhysical.lean) 从有限录入得真实变分。网格选择、测试截断、物理混合、支撑、独立性、镜像奇偶和高斯因子已接入。该层所需的两号屏蔽现已由上面的格点定理提供。
* [ObservationScale](../output/UniqueCFT/Analysis/ObservationScale.lean)、[ObservationScaleDecay](../output/UniqueCFT/Analysis/ObservationScaleDecay.lean) 与 [ObservationScaleBound](../output/UniqueCFT/Analysis/ObservationScaleBound.lean) 给出消掉四项误差的显式二幂序列。严格指数范围来自 [TwoPoint.Full](../output/UniqueCFT/Lattice/TwoPoint/Full.lean)。[VariationDilation](../output/UniqueCFT/Conformal/VariationDilation.lean) 把小球结论推至任意紧支测试。
* [Even.Moment](../output/UniqueCFT/Lattice/Even/Moment.lean) 的 `Sampling.tendsto_lattice_moment` 和 `tendsto_sampled_moment_sq_error` 已对任意阶与实际子列证明逐点极限和有界窗内强 L² 极限。逐点结论要求三方向投影分别单射，积分结论无需去对角。按每个点独立选格点奇偶类，反射夹逼结合同一场的混合矩极限。依赖 [Sample.Separated](../output/UniqueCFT/Lattice/Even/Sample/Separated.lean) 和 [WickLimit](../output/UniqueCFT/Lattice/Even/WickLimit.lean)。

## 单片变形

[PathStage](../output/UniqueCFT/Conformal/Deformation/PathStage.lean) 的 `SpatialPath.step_of_stage` 现在只需支撑与网格几何、两组站点剖面、切换前后端点的覆盖和剂量条件，加上同一子列场的伸缩协变与分离核。[PathBounds](../output/UniqueCFT/Conformal/Deformation/PathBounds.lean) 的 `StepBounds.pathBounds` 合计所有相邻片，给 [ObservationBoundDensityPath](../output/UniqueCFT/Conformal/ObservationBoundDensityPath.lean) 的 `hg.PathBounds F C A`。全域模型的任意两号在掩膜零号输入下、两号模型在各自真实输入下、非冻结局部五号中任意两号在局部掩膜输入下。由 `.pairBounds`、`.shiftBound` 得共同常数 C A，逐片均保持同一个物理输入。

* 常数选择由 full 在 [PathParameter](../output/UniqueCFT/Conformal/Deformation/PathParameter.lean) 完成。先取 `local_parameter_exists` 中的 P = 32、L = 18。令 R 为 `radial K 1`，站点剂量系数取 `profileCost 2 (8 * √(2*R))`，振幅上界 W 取 `max 8 (8 * √(2*R))`。任意方差探针下 R 未必为 1。利用 [PathAmplitude](../output/UniqueCFT/Conformal/Deformation/PathAmplitude.lean) 的 `eventually_amplitudes`，真实格距依赖的 `cellScale` 已覆盖。固定损失 δ 后由 [WindowScale](../output/UniqueCFT/Conformal/Deformation/WindowScale.lean) 选择同一 k ≥ 128，微观格距、观测域和片数均不参与该选择。
* classification 在 [PathGrid](../output/UniqueCFT/Conformal/Deformation/PathGrid.lean) 建立平滑分片路径和两个端点。hankel 在 [PathSplit](../output/UniqueCFT/Conformal/Deformation/PathSplit.lean) 给共同有限维增广与正交分割。law 在 [PhysicalInput](../output/UniqueCFT/Conformal/Deformation/PhysicalInput.lean) 识别带掩膜与位移的输入。ding 的 [StageBoundGrid](../output/UniqueCFT/Conformal/Deformation/StageBoundGrid.lean) 负责 64 个细格宽内的剂量和全域规则性。
* scale 的 [ObservationBoundCellExterior](../output/UniqueCFT/Conformal/ObservationBoundCellExterior.lean) 与 [Localized.Window](../output/UniqueCFT/Lattice/Overlap/Localized/Window.lean) 只要求近域和可见输入处的剂量，远处仍允许大剂量。ward 的 [PathLimit](../output/UniqueCFT/Conformal/Deformation/PathLimit.lean) 给外部模型与真实输入的 `GridLimit`。hankel 的 [InputReport](../output/UniqueCFT/Conformal/Deformation/InputReport.lean) 另给真实输入与自身的 `LocalReports`。
* profiles 已从格点完成 [Collision.LocalParameter](../output/UniqueCFT/Lattice/Collision/LocalParameter.lean)、[Collision.Local](../output/UniqueCFT/Lattice/Collision/Local.lean) 与 [Collision.Modulus](../output/UniqueCFT/Lattice/Collision/Modulus.lean)。conformal_gap 的 [Probe.GridTail](../output/UniqueCFT/Conformal/Probe/GridTail.lean) 结合尾部、碰撞项和无场内域，得到 `GridLimit.estimates`。law 的 [PatchSpatial](../output/UniqueCFT/Conformal/Deformation/PatchSpatial.lean) 利用实际光滑变形和格胞向量识别 Gram 矩阵。
* profiles 的 [PathInputMoment](../output/UniqueCFT/Conformal/Deformation/PathInputMoment.lean) 给同一盒的真实输入正矩。gaussian 在 [WindowStep](../output/UniqueCFT/Conformal/Deformation/WindowStep.lean) 控制对数增量。full 在 [PathExperiment](../output/UniqueCFT/Conformal/Deformation/PathExperiment.lean) 得实际有限 Gibbs 盒的单片估计，经 [PathChange](../output/UniqueCFT/Conformal/Deformation/PathChange.lean) 和 [PathStage](../output/UniqueCFT/Conformal/Deformation/PathStage.lean) 送回无限临界态。两个像域用同一盒覆盖，两个端点保留同一个外部后验。
* classification 的 [PathFull](../output/UniqueCFT/Conformal/Deformation/PathFull.lean) 给全域与位移，full 的 [PathChart](../output/UniqueCFT/Conformal/Deformation/PathChart.lean) 给局部。三者在 [PathComplete](../output/UniqueCFT/Conformal/Deformation/PathComplete.lean) 合成 `hg.stepBounds`。宏观条件只需 N L h 与 M² L h / N 都小于同一个 `refinementThreshold q.k`，由上面的 `uniform_path_bounds` 和观察尺度选择自动保证。

## 已闭合的屏蔽

固定非冻结格胞 c 和与它不交的已显示区域 S，令输入从 S 切换到 S ∪ {c}。比较全域对数增量、同一全域模型限制到 c 的窗口所得的增量、重心化坐标图内的增量。前两者的误差为 J M⁻ʲ，后两者差的极限为零。[Entropy.Mask](../output/UniqueCFT/Observation/Entropy/Mask.lean) 的 `LimAbsMoment.replace_increment` 在两端分别作替换。整段按下列独立引理复用。

* law 在 [ObservationBoundChartLog](../output/UniqueCFT/Conformal/ObservationBoundChartLog.lean) 合并 [ObservationBoundChartKernel](../output/UniqueCFT/Conformal/ObservationBoundChartKernel.lean) 的相似协变、格点强 L² 推前和 [ObservationBoundSignalTensor](../output/UniqueCFT/Conformal/ObservationBoundSignalTensor.lean)，得到 `hg.local_log_zero`。此处只用相似变换，未预设特殊共形协变。
* ding 在 [ExternalField.Window](../output/UniqueCFT/Lattice/ExternalField/Window.lean) 给 `Mixing.exists_window_band_decay`，允许模型与实际掩膜输入错配，只需局部剂量。配分函数四项差由 [ExternalField.Partition](../output/UniqueCFT/Lattice/ExternalField/Partition.lean) 的 `Mixing.abs_log_part_le_bandCost` 控制。此前接触、擦除、升幂由 undertaking、hankel、harmonic、ding 完成。
* hankel 在 [ObservationBoundRangeAligned](../output/UniqueCFT/Conformal/ObservationBoundRangeAligned.lean) 给 `Spin.AlignedGrid.exists_band_decay`，对任意实阶 N ≥ 0 一致给出 J M⁻ᴺ。ℓ 为格胞宽度乘 m，d 为 Mℓ/64 向下取整，内半径 d、外半径 5d，原点取变形中心的格点。[ObservationBoundRangeSupport](../output/UniqueCFT/Conformal/ObservationBoundRangeSupport.lean) 给精确的内外活跃站支撑。
* full 在 [Localization](../output/UniqueCFT/Lattice/Observation/Localization.lean) 将高斯似然四项差化至纯场配分差。每个增量内消去高斯能量和零场归一常数。由 [MaskLocalization](../output/UniqueCFT/Observation/MaskLocalization.lean) 和 law 的 [ObservationBoundChartProjection](../output/UniqueCFT/Conformal/ObservationBoundChartProjection.lean)，每个站点要么看不到新格胞，要么全部落在局部窗口，故内场增量相同。
* finite_mixing 的 [ObservationBoundBoxLimit](../output/UniqueCFT/Conformal/ObservationBoundBoxLimit.lean) 由有限盒边缘和 Fatou 得真实临界态。full 在 [ObservationBoundScreenBox](../output/UniqueCFT/Conformal/ObservationBoundScreenBox.lean) 用该定理得到固定格距的 `integral_maskError_le`。随后 [ObservationBoundScreenGrid](../output/UniqueCFT/Conformal/ObservationBoundScreenGrid.lean) 的 `hg.screening_of_band` 把固定格距结论和两端的重心化误差接到原 `MaskedLog.Screening`，再由 [ObservationBoundReduction](../output/UniqueCFT/Conformal/ObservationBoundReduction.lean) 取同一常数覆盖两号和所有测试。

## 增量核验

从 `output/` 依赖已就绪的环境运行。整库 Lake、工程联合审计和 Comparator 由主会话统一调度。不要把单文件核验替代为整库或题面验收结果。

```sh
./check UniqueCFT/Conformal/ObservationBoundReduction.lean -DwarningAsError=true
./check UniqueCFT/Conformal/Deformation/PathStage.lean -DwarningAsError=true
./check UniqueCFT/Conformal/Deformation/PathChart.lean -DwarningAsError=true
./check UniqueCFT/Conformal/Deformation/PathComplete.lean -DwarningAsError=true
./check UniqueCFT/Conformal/ObservationBoundPath.lean -DwarningAsError=true
./check ../draft/FullScreenAudit.lean -DwarningAsError=true
./check ../draft/FullPathAudit.lean -DwarningAsError=true
```

若需核对各路径的直接应用，参阅 [FullChartAudit](../draft/FullChartAudit.lean)。若从早期工作树恢复，单片真实输入方向的文件是 `Deformation/PhysicalInput.lean`，其后验矩是 `Deformation/PathInputMoment.lean`，旧的 `PathInput` 不在依赖中。
