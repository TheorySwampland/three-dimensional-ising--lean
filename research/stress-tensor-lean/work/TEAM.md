# 分工

t1ht 合并公共定义、磁单位、格点模板、定标唯一性和正式接口。各端写入 `output/StressTensor/` 下互不重叠的路径。新增文件均从本单元的 `output/` 用 `./check` 单文件检查。

| 目录或模块 | 分工 |
| --- | --- |
| Measurement、Comparator/Measurement | t1ht 负责 Axis、Formula 和正式声明，measurement_tt 负责 Pair，measurement_three 负责 Triple |
| Reflection、Spin | reflection 做反射正、严格正和磁点移位，shape 做多磁点，polar 做极限识别 |
| TwoPoint、ThreePoint | tt 与 three 各负责一种相关函数的张量形式 |
| Charge | charge 主接续，polar 径向积分，window 磁窗，shape 缩放 |
| Conservation | tt 负责横向导数与接续，measurement_tt 做 Packet，polar 做 Order，three 做 Inversion，isolate 做 Isolate |
| Agreement、Contact、Ward | agreement 做分离相容性，contact 做近壳，ward 做全磁阶局部位移和迹接触 |
| Unit、Mirror、Lower | unit 做固定定标，mirror 做壳投影，measurement_three 做严格下界 |
| Kernel、KernelScale、KernelGerm | kernel 负责强核，kernel_scale 与 kernel_germ 做端点连续性与格点极限 |
| Shear、Cone、Unitarity | shear 负责双镜低能空间，cone 做正锥，charge 负责酉界，measurement_tt、reflection、tt 各做 Gram、Turn、Finite |
| Route | route 负责两色换路，isolate 做 Geometry，polynomial 做 Polynomial |
| Local、Affine、Joint | local 做局部得分，affine 做仿射格点读数，window 做互离乘积 |
| Primary、PrimaryShift、Pointwise | primary 推有限共形变换，primary_shift 控制中心化磁对，point 做点核正则性 |

本轮共 31 个子端按独立文件并行，全部共享本单元的检查队列。各分支手记保留交接时的引理参数，最终结果以[合并状态](STATE.md)为准。

## 合并

* [主端](../output/StressTensor/Construction/Main.lean)负责磁单位、单窗三阶谱提取、实际测量的中心变换和统一汇合。日常协调为 t1fw，题面现由 t1hv 维护，原线程交接名为 t1hr。未安排 Comparator。
* [双镜谱](cone.md)的解析分离由[碰撞归纳](separation.md)、[磁矩阵元](shear.md)、[轨道窗](orbit.md)、[正性和密度](agreement.md)支持。[原格装配](mirror.md)与[有号定标](unit.md)共享同一外预测。
* [仿射响应](affine.md)由[格间比较](exchange.md)、[局部观测](local.md)、[后验与噪声](kernel.md)、[平移界](translation.md)、[移动格](primary-shift.md)及[边界估计](reflection.md)支持。积分单位取磁窗的物理归一化。[原生窗口](native.md)与[双磁外测](measurement-triple.md)共享同一读数。
* [一般位移](ward.md)由 [Contact](contact.md) 及 [Taylor 各项](../output/StressTensor/Ward/Quadratic/README.md)支持。全磁阶和两磁窗检测分别在定标后和定标前使用该估计。
