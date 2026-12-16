# 唯一极限的证明入口

[原题](../input/Challenge.lean) 的首个声明在 [Comparator.Unique](../output/UniqueCFT/Comparator/Unique.lean) 中同名同类型。它只接收一个临界态。模型定理 [unique_cft_limit](../output/UniqueCFT/Model/UniqueLimit.lean) 的结论 [HasUniqueCFTLimit](../output/UniqueCFT/Model/Interface.lean) 展开后就是题面右端。证明的阅读顺序如下。编译与核验记录另见 [STATE](STATE.md)。

## 格点到取等态

1. 用 [Cube.action.exists_test](../output/UniqueCFT/Lattice/Report/Spatial/CubeAction.lean) 选立方对称、支撑严格内含的小测试函数。之后轨道、取等集、局部图与端值比较都沿用同一测试函数。
2. [plane_endpoint](../output/UniqueCFT/Model/AngularEndpoint.lean) 从临界格点态给出同一张角表、表上取等态的固定性和两列实际端值比较。角势参数、固定角带、格点预算和内外短翼比较均在选择之前证明。格点端用 [PolygonLoss.diagonal](../output/UniqueCFT/Lattice/FiniteArm/Diagonal.lean) 控制所有固定正长度的割线，再用 [IsolatedSecant](../output/UniqueCFT/Model/IsolatedSecant.lean) 转移读取。这避免交换格距趋零与零伸长处的导数。
3. 由固定性得到取等态的稳定性。[cube_hereditary](../output/UniqueCFT/Model/Report/Spatial/Hereditary.lean) 对取等集的每个非空子集工作。有孤立点时可直接取小邻域。其余情形由 [cube_chart](../output/UniqueCFT/Model/Report/Spatial/Neighborhood.lean) 给局部解析图、实际固定核和唯一后验，余下是该图的端点控制。

## 实际配对

[actual_relative](../output/UniqueCFT/Model/Report/Spatial/ActualRelative.lean) 同时给物理子列、共形场、定位半径、三级中心单射、基点内积和相对反对称差估计。中心单射见 [LinearCenter](../output/UniqueCFT/Model/Report/LinearCenter.lean)。沿弧的各阶关系来自实际 [Ward 升阶](../output/UniqueCFT/Model/Report/Spatial/ArcAscent.lean) 与 [归纳](../output/UniqueCFT/Model/Report/Spatial/ArcInduction.lean)。[ArcPairing](../output/UniqueCFT/Model/Report/Spatial/ArcPairing.lean) 将有限阶关系转为局部估计，其中使用了项目内已证的 [解析逼近](../output/UniqueCFT/Analysis/Rigidity/Approx/Artin.lean)。主定理只调用此处的推论 `L.relative hu`。

## 任意维中心

记中心漂移为 $f$，残差为 $v(x)=‖f(x)‖$，配对形式为 $ω(x)=G(x)(f(x),·)$。所需的局部原函数允许任意小的相对误差。具体定义见 [WeakLocal](../output/UniqueCFT/Analysis/Rigidity/Chain/WeakLocal.lean) 及 [WeakPrimitive](../output/UniqueCFT/Analysis/Rigidity/Chain/Radius.lean)。

* [对数切向估计](../output/UniqueCFT/Analysis/Rigidity/Velocity/LogTangent.lean) 和 [有限样本](../output/UniqueCFT/Analysis/Rigidity/Velocity/GroveVector.lean) 同时控制残差及点对差。允许点重合。先定样本容量，才选择局部半径。
* [正稀疏分解](../output/UniqueCFT/Analysis/Rigidity/Velocity/CircuitCompress.lean) 导出 [实轴上的统一选择](../output/UniqueCFT/Analysis/Rigidity/Velocity/GroveSelect.lean)。将有限分支树上的叶按深度优先顺序排列，扣掉从根到叶的仿射位移，叶测试可沿实轴同时处理。[Motion.allocate](../output/UniqueCFT/Analysis/Rigidity/Velocity/GroveInitial.lean) 选出的半径比及误差界对任意深度有效。
* [分层投影](../output/UniqueCFT/Analysis/Rigidity/Velocity/ProjectField.lean) 在与残差平方匹配的尺度插值。[vector_field](../output/UniqueCFT/Analysis/Rigidity/Velocity/GroveVectorField.lean) 给出同时作用于小球所有正残差点的速度。沿负速度运动时，残差的对数下降量可以支付短边增长。此处并不要求零残差点上的速度连续。
* [对偶梯度估计](../output/UniqueCFT/Analysis/Rigidity/Chain/PairGradient.lean) 作用在函数 $(x,a)↦a(f(x))$ 上。[pair_small](../output/UniqueCFT/Analysis/Rigidity/Chain/PairSmall.lean) 利用配对的反对称差控制自由端的功。[velocity](../output/UniqueCFT/Analysis/Rigidity/Chain/TariffVelocity.lean) 先取共同指数 $0<β<1$，再取最低下降率与半径。
* 对每条边记 $s=v(x)+v(y)$、$d=‖y-x‖$。[费用](../output/UniqueCFT/Analysis/Rigidity/Chain/Tariff.lean) 为 $ε(s+s^{β/4}d^{β/4})d$，两自由端各付 $v^{1+β}$。若梯形和的绝对值超过所有费用，取边数最少的反例，并在该边数上最大化净收益。[切断](../output/UniqueCFT/Analysis/Rigidity/Chain/TariffCut.lean) 和 [短边估计](../output/UniqueCFT/Analysis/Rigidity/Chain/TariffShort.lean) 强迫每个顶点残差为正。
* [一阶变分](../output/UniqueCFT/Analysis/Rigidity/Chain/TariffDecrease.lean) 中，内点的功相消，自由端费用严格下降，边费用的下降抵消剩余误差。[严格改进](../output/UniqueCFT/Analysis/Rigidity/Chain/TariffImprove.lean) 与极大性矛盾。故 [整链上界](../output/UniqueCFT/Analysis/Rigidity/Chain/TariffBound.lean) 对任意边数成立。[local_weak](../output/UniqueCFT/Analysis/Rigidity/Chain/TariffLocal.lean) 和 [WeakRelative](../output/UniqueCFT/Analysis/Rigidity/Chain/WeakRelative.lean) 得到所需原函数，并转回原有限维赋范空间。

本证明只用上面的功与费用不等式。[AnalyticLimit](../output/UniqueCFT/Model/AnalyticLimit.lean) 的更强同步运动前件和备用分包的符号条件都不在主声明的导入闭包中。原稿引用的次解析锥形收缩也无需当作公理。

## 返回全极限

[ChartWeak](../output/UniqueCFT/Selection/ChartWeak.lean) 与 [ChartFinal](../output/UniqueCFT/Selection/ChartFinal.lean) 将局部原函数和解析性接成 `Germ.weak_control`。结合实际配对，得到取等集每个非空子集所需的端点刚性。[hereditary_full](../output/UniqueCFT/Model/HereditaryLimit.lean) 用此前同表的端值比较推出全网格极限。[hereditary_cft](../output/UniqueCFT/Model/HereditaryLimit.lean) 通过 [Conclusion](../output/UniqueCFT/Model/Conclusion.lean) 返回原题的归一化、非高斯重建、共形性及任意正常数单位下的非零弱极限分类。
