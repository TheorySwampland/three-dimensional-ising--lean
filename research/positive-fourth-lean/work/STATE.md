# 核验状态

时间均为 UTC，净新增 Lean 行数含注释与空行，不计上游。账号为共享资源，不归算账号总消耗。

## 2026-12-12 02:17–02:22

初始化独立单元，核对评估、原稿和已核验 A、B。运行 `cd output && uv run --no-project share.py` 生成仅供本机使用的 Lake 覆盖。用 `./check-module --stdin` 对缓存做导入检查。已复核 `CriticalState.exists_fourthTangent_of_deficit` 的子列接口以及 `CriticalState.hasSupervolumeSusceptibility` 和 `CriticalState.hasFourthCumulantBound` 的传递公理，均只见标准三项。净新增 Lean 0 行。

下一步在选列上保留泡界，证明小窗亏损及四点单调性并接到同一场律。尚无新增主定理核验结论。

## 2026-12-12 02:23–02:28

[Selection](../output/PositiveFourth/Selection.lean) 在 B 的记录尺度上保留同列泡和界。[Window](../output/PositiveFourth/Window.lean) 从任意非负非零实 Schwartz 函数中取得直径至多一的小窗。窗口可远离原点，位移单射直接将每行放入 $Q_N$。[Bound](../output/PositiveFourth/Bound.lean) 给出加权格点估计。[Deficit](../output/PositiveFourth/Deficit.lean) 统一四点记号与题面分拆定义。[Limit](../output/PositiveFourth/Limit.lean) 在同一极限律上得到 $V(p)^4\le M(-\kappa_4(p))$，其中 $p$ 为非零小窗且 $V(p)>0$。

五个模块合计 355 行，经 `./check-module` 单线程增量编译。对选列、构窗、有限估计、极限估计和严格性运行 `#print axioms`，均为 `propext`、`Classical.choice`、`Quot.sound`。下一步从格点带标号的四点不等式与 Schwartz 的绝对求和证明逐项比较。

## 2026-12-12 02:28–02:31

[Spin](../output/PositiveFourth/Spin.lean) 用 A 的带标号单步 Wick 不等式证明临界自由态的四点符号，含重复格点。[Expansion](../output/PositiveFourth/Expansion.lean) 把三种配对和联合四点矩化为同指标集上的绝对收敛和。[Comparison](../output/PositiveFourth/Comparison.lean) 推出符号任意的四个测试在非负包络下的绝对值比较，再用小窗推出 `CriticalState.exists_strictFourth_tangent`。这是每个临界自由态下无额外输入的共同 OS 子列结论，严格性在选定同一场律后才量化测试。三模块增量编译通过，新增 220 行，累计 575 行。

已在导入端展开 `StrictFourth` 并查看主定理类型。对格点符号、绝对求和、极限比较和主定理的 `#print axioms` 均只见标准三项。继续整理换单位与非负分离见证、独立复现和最终核验。

## 2026-12-12 02:23–02:34

并行完成 [UnitOS](../output/PositiveFourth/UnitOS.lean)、[UnitMoment](../output/PositiveFourth/UnitMoment.lean) 和 [Unit](../output/PositiveFourth/Unit.lean) 的源码，编译串行。任一归一化探针的正方差给出唯一所用的振幅因子 $c=1/\sqrt{V(p)}$。已证弱收敛、各阶矩收敛、反射正性和 OS II 增长随该换单位传递。[Separation](../output/PositiveFourth/Separation.lean) 以 A 的光滑包络和四点比较加强 B 的见证，得到四个非负紧支撑测试，闭支撑两两不交且联合四阶累积量严格为负。

新增 316 行，累计 891 行。四模块均已编译。复核 `FourthTangent.changeUnit`、`HasOSMoments.smul`、`ProbeMomentsConverge.changeProbe_of_pos`、`connectedMoment_fieldLaw_smul`、`FourthTangent.negativeSeparatedFourth`，均只见标准三项公理。
