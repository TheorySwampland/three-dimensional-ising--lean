# 应力张量证明导读

核验范围以[接续状态](STATE.md)为准。这里按数学依赖说明各个接口如何配合。[两条冻结声明](../input/README.md)使用同一模型与磁场见证。两条证明不互相调用。

## 磁场单位与尺度

取题面中的任意临界态、正的磁场重整化函数和满足四项合取的见证。以任意归一化试函数引入方差单位。[Probe.baseline](../output/StressTensor/Probe/Main.lean)在这个单位下给出全尺度极限、共形律、所有移动中心的单磁点外部条件均值和两磁窗归一化。极限律的换算乘数为正，双磁读数要乘它的平方。

[磁相关的比较](../output/StressTensor/Magnetic.lean)给出从方差单位回到原场所需的轴向极限。[Scale.factor_limit](../output/StressTensor/Experiment/Scale/Factor.lean)说明正实数 $r$ 固定时，$z(a)r^\Delta/z(a/r)$ 趋于一。这一步只使用比值。它允许原格振幅中仍有慢变因子。

## 观测窗口

[实际读数](../output/StressTensor/Experiment/Basic.lean)固定一个物理宽度 $h$，取正奇格宽和按格宽计的截断盒。原格响应在噪声积分后与磁窗积配对。先送格距 $a$ 趋零，再送 $h$ 趋零。两个极限的次序由 [Ward.scales](../output/StressTensor/Ward/Limit.lean) 中的滤子明确给出。

* [实际单元估计](../output/StressTensor/Affine/Actual.lean)处理分数二阶矩与截断误差。[局域性](../output/StressTensor/Affine/Locality/Main.lean)及[局域观测](local.md)处理原始噪声和错配报告。
* [统一的窗口比较](../output/StressTensor/Affine/Centered.lean)将固定相对宽度的收敛传到会收缩的格宽。[中心移动](../output/StressTensor/Experiment/Transport.lean)以最近格点作平移，格点舍入误差在固定 $h$ 时消失。用光滑有限分割将远离磁窗的紧支张量分解到小立方。[相似变换](../output/StressTensor/Experiment/Similarity.lean)中两枚磁窗各保留原磁单位，质量一径向窗给出 $r^{-3}$。
* 对余弦、正弦磁窗的读取先在固定比例下比较，再通过[旋转网格的误差](../output/StressTensor/Affine/Rotated/Comparison.lean)消去有理反射的方向限制。[原生窗口](native.md)解释如何在完整外部磁记录上取同一个线性泛函，以及为什么它与两磁窗响应一致。

## 低谱、点响应和分离核

[双镜低谱排除](../output/StressTensor/Shear/Main.lean)来自临界场的酉界。[三阶空间至多一维](../output/StressTensor/Cone/Main.lean)依赖折叠正锥、[多窗闭包](orbit.md)、[四色正性](agreement.md)和[多次碰撞分离](separation.md)。两个结论分别用于排除维数三以下的项和识别维数三的方向。

[窗口的谱提取](../output/StressTensor/Extraction/Window.lean)先把一个面分量的排除传给每个偏振，使用无迹性消去剩余的标量部分。[严格谱余项](../output/StressTensor/Extraction/Gap.lean)对全体偏振共用同一指数。[收缩极限](../output/StressTensor/Extraction/Main.lean)在固定外域的 $L^2$ 范数下给出同一维数三响应，允许任意正实半径。

[先于定标的位移计算](../output/StressTensor/Lower/Radial/Ward.lean)只在两枚分离磁窗上使用，配合[卷积恢复](../output/StressTensor/Lower/Radial/Experiment.lean)检出非零响应。由此才可使用[磁对融合](../output/StressTensor/Shear/Fusion/Main.lean)和[两模板传递](../output/StressTensor/Mirror/Basis.lean)。[所有张量分量](../output/StressTensor/Unit/Representative.lean)共用这两个模板。每一槽的强预测在同一个耦合上成立，[分离背景](../output/StressTensor/Joint/Fusion.lean)中可同时取任意多枚应力和磁场插入。

## 定标与接触

[两枚外磁探针](../output/StressTensor/Probe/Detection/Main.lean)给出每个模板的非零读数。直接比较[实际原格窗](../output/StressTensor/Probe/Raw/Main.lean)与[仿射窗](../output/StressTensor/Construction/Observation.lean)，在连续倍增区间上求和，得到[有号固定单位](../output/StressTensor/Unit/Calibration.lean)。此时未使用归一化的应力磁磁三点公式。先证明有号常数非零，再用相同的外预测获得任意截断所需的线性系数界。

[一般位移估计](../output/StressTensor/Ward/Response.lean)在定标完成前已经成立。它处理全部磁阶、可能重叠的磁窗及一般光滑紧支速度。单近腿要先和局域噪声相乘，再取噪声期望。对常数近窗利用立方对称和磁荷消去，变化部分由导数界控制。[双尺度接触比较](../output/StressTensor/Contact/Bridge.lean)将这项估计接回固定一圈模板。因此用于非零检测的位移和用于最终 Ward 公式的位移来自同一个格点实验。

## 归一化和唯一性

[总装](../output/StressTensor/Construction/Main.lean)将任意混合背景中的磁对融合用于初级变换，继而得到互离点光滑性、守恒和张量相关函数的形式。[十四项性质](../output/StressTensor/Reduction.lean)结合反射正性和全速度 Ward 读出 $C_T>0$ 以及三点系数 $-3\Delta/(8\pi)$。此后[格点符号](../output/StressTensor/Sign/Positive.lean)迫使两个定标常数分别为正。[唯一性](../output/StressTensor/Calibration.lean)使用同一反足磁对的两个非零分量，仅对题面固定模板作出断言。

### 逐项核对

[题面结构](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/QFTModel/Ising3D/QuantumFieldTheory/StressTensor/Definition.lean#L22-L37)在 [stress_of_limits](../output/StressTensor/Reduction.lean#L40-L54) 一次组装。表中每一行都是同一组 $\ell,T,C$ 的结论。

| 字段 | 关键引理 | 核对点 |
| --- | --- | --- |
| `centered` | [centered](../output/StressTensor/Center.lean) | 原格逐点、原临界态 |
| `smearedLimit` | [Contact.realize](../output/StressTensor/Contact/Main.lean) | 一次应力，任意重叠磁窗 |
| `ward` | [Calibration.balance](../output/StressTensor/Construction/Displacement.lean) 与 [ward_iff_balance](../output/StressTensor/Ward/Criterion.lean) | 一般紧支速度，保留散度项 |
| `trace` | [traceless_with_contacts](../output/StressTensor/Trace.lean) | 含接触的迹测试 |
| `separatedLimit` | [MovingLimit.separated](../output/StressTensor/Moving.lean) | 任意应力及磁场槽数，允许最近格点并列 |
| `magnetic` | [represents_magnetic](../output/StressTensor/Spin/Main.lean) | 无应力时代表给定磁场律 |
| `agreement` | [Agreement.of_moving](../output/StressTensor/Agreement/Main.lean) | 分离窗上同一核的积分 |
| `smooth` | [Pointwise.smooth](../output/StressTensor/Pointwise/Main.lean) | 全部位置变量的互离开集 |
| `symmetricTraceless` | [symmetric_traceless](../output/StressTensor/Trace.lean) | 每个应力槽 |
| `conserved` | [Conservation.conserved](../output/StressTensor/Conservation/Main.lean) | 各应力点的散度 |
| `primary` | [primary_of_fusion](../output/StressTensor/Assembly.lean) | 应力维数三、磁场维数 $\Delta$，含反演 |
| `reflectionPositive` | [jointly_reflection_positive](../output/StressTensor/Reflection/Main.lean) | 正时间混合乘积的实线性组合 |
| `stressTwoPoint` | [TwoPoint.exists_formula](../output/StressTensor/TwoPoint/Main.lean) 与 [MovingLimit.stress_pair](../output/StressTensor/Moving.lean) | 同一振幅用于任意移动格点 |
| `magneticThreePoint` | [Charge.of_primary](../output/StressTensor/Charge/Main.lean) | 单位磁二点下的 $-3\Delta/(8\pi)$ |

## 原格读数

[独立证明](../output/StressTensor/Comparator/Measurement.lean)从任意给定的强版见证出发。令 $L$ 为对角剪切单位，$Z_n=z(1/n)$。在式 (C) 的两个互离构形上分别读取

$$
\frac{n^6 A_n}{L^2}\to 2C,\qquad
\frac{n^3 M_n}{L q_{2n}}\to\frac{3\Delta}{\pi}.
$$

轴向磁二点给出对数比和正性。[有限格距恒等式与商极限](../output/StressTensor/Measurement/Formula.lean)消去 $L$ 和 $Z_n$，得到同一个 $C$。$M_n$ 使用普通四自旋期望。
