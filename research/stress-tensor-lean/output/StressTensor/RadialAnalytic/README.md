# 径向插入解析性

[单磁插入](Main.lean) · [双磁记录](Pair.lean) · [平面分解](Component.lean) · [磁态非零](Probe.lean) · [磁窗定标](Normalization.lean) · [公理检查](Verify.lean)

在 Ising 磁切线的径向 Hilbert 空间上，令 `hμ : IsSubsequentialScalingLimit ν p a μ`、`hcf : IsConformalField μ Δ`。以下结论适用于题面中任意给定的磁场见证所确定的切线。

* `S_analytic hμ hcf ht` 给出正时间径向半群的算子范数实解析性。更一般的 [semigroup_analytic](Semigroup.lean) 只用对称压缩半群的加法、对称和压缩三个条件。
* `fieldAt_analytic hμ hcf hw`、`fieldAt_line_analytic hμ hcf hw v` 给出任意径向本征态在原点的联合与直线实解析性。[Interior](Interior.lean) 将结论传至开单位球内任一点。
* `pair_analytic_inside hμ hcf hm hp hc` 给出第二磁点 $c$ 满足 $0<|c|<2$ 时，球半径四上的[双磁记录](../Shear/Matrix/Cluster.lean)关于 $c$ 的实解析性。`pair_analytic` 特化到第一坐标轴的单位向量。
* `pair_smooth` 和 `pair_component` 分别实现 [Polar](../Separation/Polar.lean) 的内态光滑性和分层极坐标公式。后者需要磁态在任意镜面反射下不变。`pair_plane` 包含零能级。
* [单位磁态非零](Probe.lean)从原始正磁窗缩小极限及分离二点正系数推出，无需额外的磁态范数假设。[磁窗定标](Normalization.lean)将单位磁态的范数平方精确识别为二点幂律的系数 $b$。先用分离核的连续性同时控制两个单位磁窗，再逐个取外测试极限。任意阶的逼近见 `bumps_approximate`。

## 证明

对称压缩半群 $S$ 的[局部斜率界](../../../../unique-cft-lean/output/UniqueCFT/Analysis/Semigroup/Differentiable.lean)给 $\|S'(t)\|\le 2/t$。每阶导数从半群分解中取一个独立的时间段。在 $t>a>0$ 处，[等分估计](Bound.lean)给
$$
\|D^n S(t)\|\le(2n/a)^n\le n!\,(2\exp(1)/a)^n.
$$
在 $t>2a$ 处先取一段长度 $a$，余下 $n$ 阶同理处理，[积分余项](Semigroup.lean)因而有几何级数上界。

[伸缩传递](Scale.lean)把常数球嵌入和变化的正时间伸缩作用于插入态。在第 $i$ 个坐标，依次使用 $u\mapsto e_i/2+u/2$、乘以 $q$、$u\mapsto-e_i/8+u/2$，合成为
$$
u\longmapsto (q/4-1/8)e_i+(q/4)u.
$$
取 $q=1/2+4f_i$，原点处 $f_i=0$。余下坐标的系数乘 $4/q$ 仍解析，故可按坐标归纳，得到联合解析性。

[双磁投影](Packet.lean)先把变化磁点投影到一个与原点磁窗分离的固定小球上。第一磁窗本质有界，乘以该窗是实 $L^2$ 上有界对称算子。利用球壳分离将小球投影置于乘法之前，外球记录遂为有界线性映射作用于单磁插入。

## 核验

从 `output/` 经 `./check StressTensor/RadialAnalytic/<name>.lean` 逐模块编译。先检查 `Bound → Semigroup → Scale → Main`，再检查 `Interior`、`Packet`、`Pair`、`Component`、`Probe`、`Normalization` 和 `Verify`。二十个被查入口的公理依赖均为 `propext`、`Classical.choice`、`Quot.sound`。
