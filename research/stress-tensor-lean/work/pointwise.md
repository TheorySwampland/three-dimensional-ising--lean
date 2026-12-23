# 混合点核的联合解析性

[主证明](../output/StressTensor/Pointwise/Main.lean) 的 `StressTensor.Pointwise.smooth hm hp` 由 `MovingLimit ν z ℓ K` 和 `IsPrimary Δ K` 推出题定 `IsSmoothOffDiagonal K`。更强的 `StressTensor.Pointwise.analytic hm he k m A` 对全部应力和磁场位置给出分离点处的联合实解析性。`he : StressTensor.Pointwise.Rigid K` 只用平移与正交协变。

## 论证

* [原格收缩](../output/StressTensor/Pointwise/Lattice/Main.lean)用格点时间镜像和任意有限局部实读数的整数移位反射配对单调性，给出连续正时间词整体远离反射面后的自配对不增。格点读数的有限上界只用于固定格距，其值不必在格距间一致。
* [谱表示](../output/StressTensor/Pointwise/Hankel.lean)利用反射正性，对两正词的任意线性组合在每条无延迟及有延迟的倒整数网格上构造正 Hankel 形式。复用 Ising I 的 `HankelPositive.exists_hausdorff_measure` 和 `NonzeroQFT.exists_laplaceExtension_of_meshMoments`。实时间连续性由移动极限推出。[极化](../output/StressTensor/Pointwise/Cross.lean)将任意两词的相对平移延拓到右半平面。
* [分组](../output/StressTensor/Pointwise/Split.lean)与[切口](../output/StressTensor/Pointwise/Gap.lean)把沿一个轴的严格切口移动写成真实两正时间词的平移，保留反射后张量的两个指标。正间距可选一个固定缓冲，故[邻域中的上界](../output/StressTensor/Pointwise/Local.lean)只需分离自配对连续。空词、同种场某侧缺失和等时标签均允许。
* [三方向图册](../output/StressTensor/Pointwise/Cut.lean)将有序配置化到相邻间距及共同平移，通过 [Chart](../output/StressTensor/Pointwise/Chart.lean) 复用 `analyticAt_of_bounded_coordinate_sections`。若存在投影相等的互异点，[有理旋转](../output/StressTensor/Pointwise/Rotation.lean)将所有互异点同时送入投影互异区域，再按极化同步变换拉回。

## 适用范围

这里直接从已实现的混合格点极限取极限与解析延拓，采用了[原始分离核推导](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261211-conformal-locality/stress/kernel.md)的切口思路。没有要求格点差商收敛。对待构造的应力单槽外壳读数，本证明不提供单槽极限，也不直接给出[原稿](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261211-conformal-locality/local/point.md)面向任意可积外资料的光滑表示。题定分离核的光滑性不需要那一项额外推论。

`./check StressTensor/Pointwise/Main.lean` 已通过。[公理检查](../output/StressTensor/Pointwise/Verify.lean)已通过，`ray_extension`、`entry_cut`、`analytic`、`smooth` 均仅依赖 `propext`、`Classical.choice`、`Quot.sound`。
