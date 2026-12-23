# 双镜轨道读数的均方收敛

[原论证](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261211-scale-rigidity/mirror/cone.md)中式 (5) 后的两色轨道读数已接到 [Cone.Loading](../output/StressTensor/Cone/Loading.lean)。下列声明位于 `StressTensor.Orbit`，总入口为 [Main](../output/StressTensor/Orbit/Main.lean)。

## 接口

* [Loading](../output/StressTensor/Orbit/Loading.lean) 的 `loading hc w hK seed` 证明 `Cone.Loading w seed`。这里 `hc` 是同一临界态的题面磁场见证，`w` 是用方差归一化的磁场实现，`hK` 是其场律的分离磁矩表示。两处场律无需定义相等。种子存在性见 [Seed](../output/StressTensor/Orbit/Seed.lean)。
* [Products](../output/StressTensor/Orbit/Products.lean) 的 `products w hK seed` 证明 `Cone.Products μ seed`。光滑尺度趋零时，任意有限积的期望可插入任意本质有界可测实乘子。允许空积和重叠窗，每个窗自身须满足 [Window](../output/StressTensor/ParityBridge/WindowBase.lean) 的正镜像间距。
* `exists_strong hc w hK seed hw` 给出同一可测读数 $J$，同时满足 `Observed`、`Mollifies` 与两条路径的 $L^2$ 强收敛。第一条是耦合空间上的实际格点读数，允许任意可测采样网格且误差至多一格。第二条是原场上的光滑轨道和，允许任意正尺度序列趋零。对各自满足 `Mollifies` 的任意读数，`realized_product` 与 `smooth_product` 证明有限积也分别强收敛。定义 `MeanSquare` 明列极限及序列尾部的平方可积性、误差平方积分趋零。

## 证明

1. [Basic](../output/StressTensor/Orbit/Basic.lean) 先取整中心，再在原格施加双镜。反射后的网格仍满足一格界。[Raw](../output/StressTensor/Orbit/Raw.lean) 证明四项和严格等于 `Route.orbitAverage`，沿用 [Chamber](../output/StressTensor/Route/Polynomial/Chamber.lean) 的模长平方可读性。
2. [Graph](../output/StressTensor/Orbit/Graph.lean) 把 Wick 配对看成积分变量上的图。每个变量只贡献两个磁点，故其度数至多二。[Marginal](../output/StressTensor/Orbit/Marginal.lean) 逐变量积分，异中心边使用平移后的可积平方幂核，同中心自环使用正间距。[Envelope](../output/StressTensor/Orbit/Envelope.lean) 利用幂指数严格小于 $3/2$ 的余量得到一致可积性。另有 [Bound](../output/StressTensor/Orbit/Bound.lean) 的 `average_sq_bound`，适用于整组互离窗的联合有界权。
3. [Moving](../output/StressTensor/Orbit/Moving.lean) 以 `magnetic_stable` 和探针夹逼得到移动点极限。[Displacement](../output/StressTensor/Orbit/Displacement.lean) 将两份读数交叉展开，两槽独立平移和格距同时趋零时的均方位移成本趋零。异中心的偶遇为零测集，仍允许微观格点重合。
4. [Regularize](../output/StressTensor/Orbit/Regularize.lean) 对两槽平移使用归一光滑核和 Jensen 不等式，得到均方误差一致估计。结合 [固定宽度收敛](../output/StressTensor/Route/Polynomial/Regular.lean) 与 [Recovery](../output/StressTensor/Orbit/Recovery.lean) 的 $L^1$ 等距嵌入回传得到 `joint_limit`。
5. [Power](../output/StressTensor/Orbit/Power.lean) 用重复中心取样控制任意次矩。[SmoothPower](../output/StressTensor/Orbit/SmoothPower.lean) 迭代平方估计并用 Fatou 引理传入连续场，控制所有二幂阶矩。[Strong](../output/StressTensor/Orbit/Strong.lean) 用四阶矩界把依概率收敛提升为均方收敛，有限个窗的乘积仅需各窗单独的高阶矩。

## 核验

在 `output/` 中使用共享入口 `./check StressTensor/Orbit/<name>.lean`。已逐文件通过 33 个模块。[Verify](../output/StressTensor/Orbit/Verify.lean) 对 15 个关键声明执行 `#print axioms`，均仅含 `propext`、`Classical.choice`、`Quot.sound`。未运行全仓构建、Comparator 或独立内核重放。

* 本目录内的顺序为 Match、Basic、Seed、Integral、Square、Bound、Marginal、Edge、Graph、Uniform、Envelope、Moving、Place、Drift、Cross、Displacement、Jensen、Regularize、Recovery、Transfer、Single、Raw、Loading、Repeat、Power、Dyadic、SmoothPower、Budget、Products、Strong、Realized、Main、Verify。
* 跨目录需按 import 顺序复用 Separation.Basic、Spin.Main、Charge.Window.Bump、Route.Polynomial.Chamber、Route.Polynomial.Regular 及其子模块、Cone.Loading。先建 Orbit.Basic、Seed、Place 后可编译对应依赖。上游直接复用 UniqueCFT 的格点 Wick、采样、耦合与磁矩表示引理。
* 本支处理给定磁场实现下的双镜辅助读数。正锥主方向的单纯性仍由 Cone 等分支整合。此处未直接证明 v2 两个题面声明。
