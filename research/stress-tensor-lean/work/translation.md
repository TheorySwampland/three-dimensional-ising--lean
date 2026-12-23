# 原格平移

[主入口](../output/StressTensor/Affine/Translation/Main.lean) · [乘积估计](../output/StressTensor/Affine/Translation/Estimate.lean) · [刚性消去](../output/StressTensor/Affine/Translation/Rigid.lean) · [资料](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261211-conformal-locality/choice/drift/power.md)

范围为 v2 强版 `be72ea4259abe2bd` 的原格平移分支。命名空间为 `StressTensor.Affine.Translation`。原格读数 `fc51a378dcb8e3b2` 另见[主单元记录](STATE.md)。本分支已消去平移分数的局部二阶矩前提，未单独证明强版存在性。

## 接口

* [Main](../output/StressTensor/Affine/Translation/Main.lean) 中 `exists_mean_score_power ν hd L` 在 [Geometry](../output/StressTensor/Affine/Translation/Geometry.lean) 下给出原格自旋上噪声平均分数的绝对一阶矩上界 $C s^{-κ}$。所有 $1≤M≤s^η$ 及合规分片掩膜共用常数。模型信号为逐站实系数乘临界自旋，真实信号允许任意合规子集改用独立白噪声。
* [Fourth](../output/StressTensor/Affine/Translation/Fourth.lean) 中 `exists_fourth_power` 允许测试同时依赖低模、全部有限自旋和换路后的独立备用噪声。对每个合规分片给出同一投影，先于测试选取。估计右端为 $C s^{-κ}$ 乘测试的实际 $L^4$ 范数。
* [Estimate](../output/StressTensor/Affine/Translation/Estimate.lean) 中 `exists_product_power ν hd L` 给出上述模型中原稿式 (1)。对任意可测的低模函数 $f(PY)$ 和任意可积自旋函数 $G$，右端为 $C s^{-κ}‖f(PY)‖_8‖E[|G|∣σ_D]‖_8$。[条件均值](../output/StressTensor/Affine/Translation/Condition.lean) 直接取有限圆柱集平均，条件区域为 $D$ 本身。分离外测分支使用共同阈值 $R₀$，对 $D⊆\mathrm{outerBox}(R)$、外部支撑满足 `Outside R T` 的有号测试给出 $K E|G|$。[External](../output/StressTensor/Affine/Translation/External.lean) 的 `Fourth.external` 另允许有号权依赖任意独立外噪声。未将原稿一般多路向量观测另作定义。
* [Mixed](../output/StressTensor/Affine/Translation/Mixed.lean) 中 `uniform_displacement ν` 先选 $η,κ>0$ 再量化张量 $A$。原网格和精度变化两个实验均已包含中心化与两重独立优先平均。当 $s≤t≤3s$ 且 $64≤R/t≤s^η$ 时，因速度原点位移而加的常向量贡献至多 $J_A (R/t)s^{-κ}$。也可按 `exists_displacement ν A` 取单个张量。
* [WindowRate](../output/StressTensor/Affine/Translation/WindowRate.lean) 与 [Main](../output/StressTensor/Affine/Translation/Main.lean) 给出 `exists_window_power ν m`。真实分数和全磁 Wick 乘积在同一双噪声空间配对。任意固定磁阶、任意中心与可见分片均有 $C s^{-κ}(B n^3\operatorname{arm}(n))^m$ 上界。磁腿可互相重叠。逐腿系数绝对值至多 $B$，单位格差分至多 $B/s$。
* [Moving](../output/StressTensor/Affine/Translation/Moving.lean) 中 `constant_limit` 和 `moving_limit` 允许格距变化时任意改变网格中心与可见分片集合。固定物理宽度 $0<h<1$，任意 $R≥1$，对所有逐分量 $O(s)$ 的常速度及任意距原点 $O(a^{-1})$ 的矩阵重锚定，实际全磁配对沿实数 $a→0^+$ 趋零。
* [Center](../output/StressTensor/Affine/Translation/Center.lean) 中 `Along.grid` 将任意运动网格和掩膜的子列判据提升到固定宽度的整网格趋零。使用[最大值选取](../output/StressTensor/Affine/Translation/Subsequence.lean)统一有限掩膜，再用 [Raw](../output/StressTensor/Affine/Translation/Raw.lean) 的有磁窗和空磁窗两个配对中心化。每个格距的偏移求和均包括与边界相交的单元。
* [Rigid](../output/StressTensor/Affine/Translation/Rigid.lean) 中 `rigid_vanishes hc hR f v` 在任意磁场见证 `hc : IsMagneticCFTLimit ν z μ W Δ`、$R≥1$ 下给出整个 [Ward.Cancellation](../output/StressTensor/Ward/Balance.lean) 的 `shift` 分量。格距先于物理宽度趋零，无须固定磁窗之间的分离。

## 证明

* [Shift](../output/StressTensor/Affine/Translation/Shift.lean) 复用有限自旋边际和平移不变性。[Remainder](../output/StressTensor/Affine/Translation/Remainder.lean) 在整格移动的两个端点控制对数似然余量，[Low](../output/StressTensor/Affine/Translation/Low.lean) 借助 [Edge](../output/StressTensor/Affine/Edge/Partition.lean) 的平面位移矩得到低模小量。
* [Chi](../output/StressTensor/Affine/Translation/Chi.lean) 使用固定阶放大重叠与正负四阶矩控制条件高模的加权平方差。[Compression](../output/StressTensor/Affine/Translation/Compression.lean) 的 `test_bound` 保持二阶分数在真实数据律下。这样避开原稿对高阶高斯超压缩的调用。低高模输入来自 [Amplified](../output/StressTensor/Affine/Amplified/Input.lean) 和 [Replica](../output/StressTensor/Affine/Replica/Main.lean)，分数二阶界来自 [Norm](../output/StressTensor/Affine/Norm/Main.lean)。
* [Switch](../output/StressTensor/Affine/Translation/Switch.lean) 在物理样本空间对换两路噪声。[Detector](../output/StressTensor/Affine/Translation/Detector.lean) 直接把可见部分逐块常值的全 Wick 乘积认作低模测试。[Ward.Resolution](../output/StressTensor/Ward/Resolution.lean) 删除跨掩膜的块，误差由 [Ward.Error](../output/StressTensor/Ward/Error.lean) 的原格二阶估计支付。全磁窗结论未先积掉近腿的共享噪声。
* [Physical](../output/StressTensor/Affine/Translation/Physical.lean) 用原题任意磁场见证的轴向极限控制 $z(a)\operatorname{arm}(⌊R/a⌋)$，没有选择规范见证或纯幂振幅。[Whole](../output/StressTensor/Affine/Translation/Whole.lean) 用格点中心注入与偏移基数 $s^3$ 给总格数的三次界。

## 复核

仅在本单元 `output/` 中运行 `./check StressTensor/Affine/Translation/<name>.lean`。逐个模块复用已有上游对象。若重建，先按导入生成 [Shift](../output/StressTensor/Affine/Translation/Shift.lean) 和 [Block](../output/StressTensor/Affine/Translation/Block.lean)，再交错检查相邻分支的依赖。磁窗近似使用 [Ward.Resolution](../output/StressTensor/Ward/Resolution.lean)，后者仅回依 [Power](../output/StressTensor/Affine/Translation/Power.lean)，应先检查 Power 再到 Window。最终执行 `./check StressTensor/Affine/Translation/Verify.lean` 查看声明公理。严格增量检查和声明公理查询不等于正式 Comparator 核验。

2026-12-17 04:04 UTC 完成 52 个本分支模块的逐文件严格检查，调整统一位移指数后复查了本支受影响下游。[Verify](../output/StressTensor/Affine/Translation/Verify.lean) 的 22 项声明仅列出 `propext`、`Classical.choice` 和 `Quot.sound`。
