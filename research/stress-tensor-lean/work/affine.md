# 幂宽仿射单元

[实际单元](../output/StressTensor/Affine/Grid.lean) · [单元切换](../output/StressTensor/Affine/Bound.lean) · [外测](../output/StressTensor/Affine/Window.lean) · [原推导](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261212-ising-trace-ward/unit.md)

范围为 v2 强版中幂宽仿射读数的构造、截断及分离外测。主命题指纹为 `be72ea4259abe2bd`，原格系数命题为 `fc51a378dcb8e3b2`。复查时在本单元的 `output` 下调用 `./check StressTensor/Affine/模块.lean`。本分支直接维护的 50 个一级 Lean 文件均已逐个严格增量检查。全题的合并与依赖复验以主端记录为准。

## 入口

* [Affine.Unit](../output/StressTensor/Affine/Unit.lean) 的 `family_power ν hδ` 和 `family_reading h hδ` 同时选择两个换格指数、幂宽幂次、截断幂次与误差幂次。[FamilyForecast](../output/StressTensor/Affine/FamilyForecast.lean) 的 `Forecast` 对所有矩阵、标量窗和外测半径先选同一常数及阈值，实际投影满足 $C H \|\rho\|_{C^2}$ 与 $C H \|\rho\|_{C^2} R^{-\tau}$ 的两界。$H$ 是矩阵各项绝对值的任一共同上盖，测试范数为零、一、二阶导数的一致范数最大值。
* [Affine.Main](../output/StressTensor/Affine/Main.lean) 的 `uniform ν` 先于矩阵、窗口和磁腿选择两个严格正幂。其前提仅有实际临界状态。$\rho$ 的闭支撑限制为 $\Vert x\Vert_\infty<1/8$，任意有限外测距中心超过 $R/2$。`bump_bound ν` 给固定核 `Bump.φ 1` 所需的一致上盖。
* [Affine.Centered](../output/StressTensor/Affine/Centered.lean) 的 `centered_experiment h` 与 `Centered.centered h` 从磁场见证原四项给出 $\exists\beta,\kappa$ 的 `Experiment.Centered ν z β κ`。本模块复用 `Local.Embedding.fixed` 的固定相对宽度极限，余下一切估计由实际临界格点给出。
* [Affine.Reading](../output/StressTensor/Affine/Reading.lean) 的 `exists_reading h hδ` 对任意正间隙选同一组幂宽、截断和误差指数，给出所有有限磁阶与任意常无迹张量的完整实格距极限。各磁窗可以彼此相交。结论中的极限是 `Experiment.reading`，核的独立构造与识别属其他模块。

## 格点读数

* [Signal](../output/StressTensor/Affine/Signal.lean)、[Noise](../output/StressTensor/Affine/Noise.lean)、[Score](../output/StressTensor/Affine/Score.lean) 用实际临界原格状态的一阶邻域边际，保留真噪声和替换噪声两路。每个分量的速度乘以一步中心差商，再加标量增益。只在参数零处取对数密度的方向导数。
* [Cell](../output/StressTensor/Affine/Cell.lean)、[Law](../output/StressTensor/Affine/Law.lean)、[Response](../output/StressTensor/Affine/Response.lean) 给出有限顺序平均、中心化和全报告配对恒等式。复用 `UniqueCFT.Observation` 的优先顺序望远镜、有限边际、标准高斯分解和 `StressTensor.Local` 的分数。
* [Grid](../output/StressTensor/Affine/Grid.lean) 的 `affineIncrement` 是噪声积掉后的中心增量，`fixed` 乘以 $s^{-3}$，`profile` 取最近正奇格宽 $s$ 和 $M=(R/s)^\omega$。[Cube](../output/StressTensor/Affine/Cube.lean) 及 [Character](../output/StressTensor/Affine/Character.lean) 已给出两种纯字符和立方协变。[Offset](../output/StressTensor/Affine/Offset.lean) 与 [Readout](../output/StressTensor/Affine/Readout.lean) 处理偏移平均、重新锚定、实际平移及 `full_grid` 等式。

## 缩域

* [Padding](../output/StressTensor/Affine/Padding.lean) 在任意实扰动参数上先证零扩充后密度相等，给出 `score_pad`、`meanScore_pad` 和零强度坐标无关性。[Jensen](../output/StressTensor/Affine/Jensen.lean) 可把不同噪声耦合的二阶界转为两项 `meanScore` 误差。
* [Relay](../output/StressTensor/Affine/Relay.lean) 与 [Coupled](../output/StressTensor/Affine/Coupled.lean) 用同一个保测映射把较强共同报告转回自旋与两路真实噪声。仅改变可见掩膜或删去若干坐标时提供精确的未去噪比较。[Restriction](../output/StressTensor/Affine/Restriction.lean) 复用 `Affine.Exchange.average_restrict`，小域的噪声、顺序和中心化均与填零大域一致。
* [Shrink](../output/StressTensor/Affine/Shrink.lean) 从 `Locality.RawShrink` 逐掩膜比较推出含真噪声和去噪后的单元比较。[Mass](../output/StressTensor/Affine/Mass.lean) 从小盒全分数与单元缩域推出任意截断的二次矩上界。[Bound](../output/StressTensor/Affine/Bound.lean) 复用 `Norm.global_bound` 和 `Unit.tail_of_crop`。其中 `RawEstimate.cropMoment`、`tail`、`mass`、`size`、`rough` 均需要 $\alpha\le 1\le d$ 的逐掩膜 `RawEstimate`。

## 外测

* [Exterior](../output/StressTensor/Affine/Exterior.lean) 已无附加前提给出固定比例的正负外部测试界。取内窗半宽 $R/8$，共同域半宽 $R/4$，磁腿支撑在半宽 $R/2$ 外。[Truncate](../output/StressTensor/Affine/Truncate.lean) 与 [Comparison](../output/StressTensor/Affine/Comparison.lean) 把两次独立裁域和 `FullComparison` 合成 `CutComparison`。
* [Chain](../output/StressTensor/Affine/Chain.lean) 用三倍奇格宽逐级比较，保留终点初等误差和起点平移误差，无步数损失。[Limit](../output/StressTensor/Affine/Limit.lean) 的 `window_limit` 只需小固定相对宽度的 `CoarseLimit`。与 [Estimate](../output/StressTensor/Affine/Estimate.lean) 的变化幂界合并后，[Window](../output/StressTensor/Affine/Window.lean) 提供含任意多个可重叠磁窗的 `profile_witness` 及固定极化探针的 `profile_of_full`。格距取全实数趋于零。

## 合并与核对

* [Actual](../output/StressTensor/Affine/Actual.lean) 用 `Locality.raw_estimate` 和 `Locality.scale` 实际消除了逐掩膜前提，提供 `crop_moment`、`fixed_tail`、`mass_bound`、`actual_size`、`raw_uniform` 和 `noisy_mass`。最后一条同时作用于任意有界矩阵、任意中心和所有 $M\ge4$，保留两路真实噪声。
* [Uniform](../output/StressTensor/Affine/Uniform.lean) 对同一外测冻结测量半径，按奇宽几何放大到小固定比例，导出全域和截断的有界性。[Fixed](../output/StressTensor/Affine/Fixed.lean) 给所有足够小的固定相对宽度同一常数。[Variable](../output/StressTensor/Affine/Variable.lean) 给实幂宽、外测任意及 $R\le S\le 2R$ 的统一变化界。[Forecast](../output/StressTensor/Affine/Forecast.lean) 逐一测试壳层模式，再转成实际条件预测几乎处处的绝对值上盖。此步先固定矩阵和光滑窗。[FamilyRate](../output/StressTensor/Affine/FamilyRate.lean)、[FamilyChain](../output/StressTensor/Affine/FamilyChain.lean)、[FamilyPower](../output/StressTensor/Affine/FamilyPower.lean) 和 [FamilyMatrix](../output/StressTensor/Affine/FamilyMatrix.lean) 再将常数和阈值对矩阵、光滑窗统一。
* 以 `./check StressTensor/Affine/Audit.lean` 审计的 13 项声明均只列 `propext`、`Classical.choice`、`Quot.sound`。此检查仅涉及仿射分支，主定理与独立内核复验由主端负责。
