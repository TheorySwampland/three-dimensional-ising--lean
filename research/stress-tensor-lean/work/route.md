# 斜镜换路和四面平均

[有限盒主引理](../output/StressTensor/Route/Comparison.lean) · [轴键](../output/StressTensor/Route/Axial.lean) · [方格](../output/StressTensor/Route/Face.lean) · [外预测](../output/StressTensor/Route/Forecast.lean) · [增长](../output/StressTensor/Route/Growth.lean)

## 结论

取题面临界态 ν，令 `axis N` 是第三坐标为整数 N 的轴点。沿用[换路稿](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261212-ising-trace-ward/route.md)的 J，`J 0` 表示真正的最近邻键差，`J h` 在 h>0 时表示相沿两坐标轴、离中心 h 格的两对自旋乘积之差。`Jface 0` 是题面四个邻面元的平均，`Jface h` 在 h>0 时是边长 2h 的正方形上两条对角磁对之差。

* `StressTensor.Route.diagonal_comparison` 在任意不同整数轴心成立。常数 $0<c<1$ 同时适用于任意临界态和任意正整数 $h$。把一端 $J_h$ 换成 $J_1$ 或 $J_0$ 后，普通期望在原值的 $c^h$ 与 $c^{-h}$ 倍之间，另一端可以是任意 $J_k$。所有这些配对非负。两端同时更换时指数为 $2h$。原格 `shearCorrelation` 对应的直接下界是 `Route.compare`。
* `StressTensor.Route.face_comparison` 给出四面平均的同型**下界**和非负性。这一结论采用坐标站镜，直接以题面中的平均为短端。大端是偶数边长方格。该命题没有断言半格镜上单个奇数边长方格的比较。直接下界为 `Route.compare_face`。
* `Route.forecast_pair` 给任意两个有限支撑格点读数在任意方向上的移位配对上界，右端是二者第一外层条件均值的二次范数之积。令两个半径相同并取第三轴即得 `Route.forecast_square`。联立以上比较，`Route.forecast_lower` 给两个实际单位模板同时适用的平方下界。
* `growth_diagonal` 和 `growth_face` 分别把某个固定大磁对的增长传给题面两个单位模板。前提是该长磁对已经增长，且其轴向自配对在固定分离比例上控制外预测范数的平方。对原命题需另证这两项分析输入。
* [Fixed](../output/StressTensor/Route/Fixed.lean) 和 [FixedFace](../output/StressTensor/Route/FixedFace.lean) 将自配对下界推广至任意固定目标长度 f，常数为 $c^{2(h+f)}$。轴键源长度 h 可取零，面元源长度要求 h 正。面元从正长度变到任意另一正长度也允许反向比较。相同两项分析输入给出 `growth_fixed` 和 `growth_fixed_face`。

## 有限盒证明

[Geometry](../output/StressTensor/Route/Geometry/Main.lean) 保留每条原格边，折叠到斜镜或站镜的闭腔，由此得到有界关联度。四颜色取 `A,B,C,D` 顺次对应 `0,1,2,3`，双奇颜色取负号。轨道作用能把任意自旋配置的所有合法颜色同时调至非负。因而任意颜色单项式要么逐点非负，要么对保持全部颜色模长不变的一个置换反对称。见 [Sign](../output/StressTensor/Route/Sign.lean)。

[Polynomial](polynomial.md) 由有限字母上的 Taylor 多项式和低阶插值修正，精确正系数展开每个边色因子和吸收一个插入后的余量。对于合法正多项式，若在开腔代表 x 的局部次数最多 n，则插入 $A(x)^2D(x)^2$ 的代价至多 $32·2^n$。证明只用单站翻转。原配置和翻转 x 后的配置至少有一个在此轨道的四种颜色模长都等于 $1/2$，且外面所有颜色不变。见 [Full](../output/StressTensor/Route/Full.lean)。两个颜色依次跨相同边移送给出局部比较。沿轴行进到最后一格，只需把偶色移到镜交线。

[Diamond](../output/StressTensor/Route/Diamond.lean) 处理坐标站镜。以 $a=(1,0)$，$b=(0,1)$，$z=(1,1)$ 简记同一层的格点。四面平均的负值为 $A(0)D(z)+B(a)C(b)$。从角点的 $A(z)D(z)$ 出发，有

$$
A(a)^2+A(b)^2+B(a)^2 C(b)^2=1+A(a)^2 A(b)^2.
$$

前两项分别通过轴点 a、b 的偶色折线路径控制，第三项利用 $A(z)D(z)=B(z)C(z)$ 通过两条不同颜色的边控制。右边第二项的外测配对非负，因而给出统一下界。

## 核查

[Verify](../output/StressTensor/Route/Verify.lean) 经共享单文件增量检查，31 个关键定理的公理依赖均为 `propext`、`Classical.choice`、`Quot.sound`。路径均限本单元。轴向、四面比较不需要额外的连续极限、谱或外预测假设。

## 移动磁对

[Pair/Limit](../output/StressTensor/Route/Pair/Limit.lean) 以实际单点预测的统一有界性将两个 L² 极限相乘。[Pair/Projection](../output/StressTensor/Route/Pair/Projection.lean) 把原格两磁点换为互不相交的小立方体外预测，证明它们在共同外壳上的正交投影未变。由 `Kernel.Cubic` 的强核收敛得到任意移动格点对的 L² 极限。只要本组磁见证给出的 `Joint.MagneticFamily`，无需预先知道应力收敛。

[Pair/Moving](../output/StressTensor/Route/Pair/Moving.lean) 给出 `tendsto_J`、`tendsto_Jface`。在 $a_j h_j→t>0$、$a_j o_j→x$ 时，预测半径满足 $ρ≥4r$ 即可。轴与面的 r 分别是 $t$、$\sqrt{2}t$。量纲因子均是题给磁单位的平方。极限是同一 `D.pairForecast` 的两个正交方向之差。

[Pair/Origin](../output/StressTensor/Route/Pair/Origin.lean) 提供同一预测在原点的向量和纯格点范数极限，[Pair/Shift](../output/StressTensor/Route/Pair/Shift.lean) 将移动读数改写为原点模板平移。[Pair/Inner](../output/StressTensor/Route/Pair/Inner.lean) 给出任意两支撑、任意两半径在两个外层可相接而不触及对方内部时两外预测的精确内积等式，右端为原格读数的实际期望。

[Pair/Signed](../output/StressTensor/Route/Pair/Signed.lean) 以题给临界态及磁缩放见证构造 `Mirror.SignedTest`。令两壳半径为 $1/8$，中心相隔一个连续单位。固定 h 可以取零。任意实磁长度 $t>0$ 满足 $4r≤1/8$，且连续正交磁对差在观测方向上与指定符号乘积严格为正，即得有号测试。该严格符号由连续分支另证。主入口为 [Route/Main](../output/StressTensor/Route/Main.lean)。验证文件仅用于公理核查。

## 外磁测试

承接 Local 分支中的[分离窗](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261212-ising-trace-ward/cell.md)磁测试部分。

* [Local/Remote/Main](../output/StressTensor/Local/Remote/Main.lean) 给出外磁测量 `sensor` 在格胞归一指标的嵌入下的强二次极限。允许任意实 $R_n→∞$、正整数趋向无穷的 $s_n$，要求 $s_n/R_n→δ>0$，格中心在物理单位下趋于 y。实测试 f 的支撑紧含在 $δ M<‖v-y‖<δ L$ 内。极限为 $δ^3\sqrt{δ^{-2Δ}} f(δ u+y)$。由实际间距 $s_n$ 的原格二点矩和磁见证识别幅值。小盒上系数最终严格消失，整盒上的原信号读数与平移原格磁化逐点相同。
* [Local/Remote/Continuity](../output/StressTensor/Local/Remote/Continuity.lean) 给出双磁 Wick 测试与余弦的标准高斯平移平均、八阶统一矩界及任意变维空间的四阶连续性。二次 Wick 的矩界分别对两个槽齐次。只要求同一个 n 的两份测试已放在共同空间。
* [Local/Remote/Report](../output/StressTensor/Local/Remote/Report.lean) 取任意两个有限盒 $D⊆T$，用两份标准高斯拼接，把局部分数与外磁测量的乘积精确改写成 T 上一次积分。任意掩码 I 均可。权重是只在 $D∖I$ 截去信号的真实混合密度。[Local/Remote/Polynomial](../output/StressTensor/Local/Remote/Polynomial.lean) 的 `magnetic_report` 允许任意有限磁槽，包括相交、重复或空积。
* [Local/Remote/Power](../output/StressTensor/Local/Remote/Power.lean) 把已有的混合模型报告估计用于零信号，给出所有正整数阶的 Wick 绝对矩界。对各槽的主控幅度先取严格正数，再降到真实范数，所以零槽也保留全部齐次性。[Local/Remote/Difference](../output/StressTensor/Local/Remote/Difference.lean) 逐槽替换得到任意磁数的跨空间四阶连续性。
* [Local/Remote/Joint](../output/StressTensor/Local/Remote/Joint.lean) 的 `polynomial_family` 适用于任意共同实内积空间中的等距嵌入，包括双噪声。每槽只需嵌入后强收敛。[Local/Remote/Schedule](../output/StressTensor/Local/Remote/Schedule.lean) 的 `sensor_test` 由真实外磁窗直接构造 `Schedule.Test`，可接局部分数弱收敛分支。
* [Local/Remote/Verify](../output/StressTensor/Local/Remote/Verify.lean) 已对 30 条关键定理做公理核查，依赖同上。

## 旋转外窗

[Local/RotatedSensor/Main](../output/StressTensor/Local/RotatedSensor/Main.lean) 用瓦片宽度的极限比 δ 将两个移动中心带到同一个物理空间。令 U 是给定 Householder 反射。旧侧为测试的拉回、中心 $Uy$ 和截断 $2L$。新侧为原测试、中心 y 和截断 $4L$，再按 U 作等距变换。条件是两个实际测试分别支撑在离相应中心的最大范数介于 $2δM$ 和 $δL$ 之间的开环带内，$2M<L$。两侧的嵌入向量收敛到同一个极限。

[Support](../output/StressTensor/Local/RotatedSensor/Support.lean) 证明新侧传感器在 $2M$ 盒内最终严格消失，信号截到半径 $2L$ 的旋转盒仍给出完整磁化。[Report](../output/StressTensor/Local/RotatedSensor/Report.lean) 在任意优先集合上把新侧的局部分数与余弦配对精确改写成 `Schedule.masked` 对实际旋转掩码的单次标准高斯积分。两种分数与密度联合极限的比较由测量分支和 Local 分支接入。[Verify](../output/StressTensor/Local/RotatedSensor/Verify.lean) 的 9 条关键定理均仅用上述三项公理。
