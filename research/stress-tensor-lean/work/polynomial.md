# 换路中的非负展开

## 有限体积

* [Main](../output/StressTensor/Route/Polynomial/Main.lean) 在任意有限实数集 $S$ 上对 $\beta>0$ 证明，存在同一个 $0<d<1$、同一个截断阶 $n$，使 $e^{\beta t}$ 和 $e^{\beta t}(1-dt)$ 均可在 $S$ 上精确写为非负系数多项式。取 $d_n=1/(n+1)$，两种目标与指数级数前 $n$ 项的逐点误差均趋零。用 Lagrange 插值纠正有限点误差，只有固定的低次系数变化。修正系数逐个趋零，原级数每个系数严格为正，所以在所有充分大的阶上都得到精确正系数展开。
* [Alphabet](../output/StressTensor/Route/Polynomial/Alphabet.lean) 给出含盒外零值的统一有限字母。[Weight](../output/StressTensor/Route/Polynomial/Weight.lean) 将原指数权重按每条原格边和四种颜色分解。折叠边保留其重数。每枚轨道邻接至多 24 条有标号边，所以固定轨道上的多项式次数至多 $24\cdot4\cdot2n$。选中一条边的一个颜色因子时，取出该因子并代入第二个展开即可得到吸收。统一接口为 `StressTensor.Route.Polynomial.expansion`，依赖 [Edges](../output/StressTensor/Route/Geometry/Basic.lean) 的折叠实现；[两种具体折叠](../output/StressTensor/Route/Geometry/Main.lean) 都可直接使用。
* [Face](../output/StressTensor/Route/Polynomial/Face.lean) 核对坐标镜下的 $-J_{\rm face}$，正整数尺度为 $8AD$，零尺度为 $A(0,0)D(1,1)+B(1,0)C(0,1)$，并证明退化镜轴上的平方和恒等式。[Limit](../output/StressTensor/Route/Polynomial/Limit.lean) 用已有的 `UniqueCFT.Mixing.tendsto_box_average` 将所有实值有限支撑自旋观测、含重叠的乘积、沿轴键差与面元差配对送到原临界态。

## 无限体积

* [Infinite](../output/StressTensor/Route/Polynomial/Infinite.lean) 定义 `InfiniteGood` 为有有限支撑且在所有充分大自由盒内为非负系数颜色多项式的读数。`ReadsSquares` 只要求取决于有限枚合法点上的颜色平方，允许有号函数或非多项式函数。两类均对有限和、有限积封闭。
* [Sandwich](../output/StressTensor/Route/Polynomial/Sandwich.lean) 通过 [Good.nonneg](../output/StressTensor/Route/Sign.lean) 和热力学极限证明，若 $F,G$ 属于第一类、$W$ 属于第二类，则对所有 $b\in\mathbb R$ 有 $E[FG(b+W)^2]\ge0$。判别式给出 $E[FGW]^2\le E[FG]\,E[FGW^2]$，分母为零时也适用。这里尚未声称任意归一化壳消息都属于该锥。
* [Reading](../output/StressTensor/Route/Polynomial/Reading.lean)、[Character](../output/StressTensor/Route/Polynomial/Character.lean) 和 [Average](../output/StressTensor/Route/Polynomial/Average.lean) 用四颜色平方的 Walsh 变换处理同位插入和有界物理窗平均。[Chamber](../output/StressTensor/Route/Polynomial/Chamber.lean) 再把轨道中心改到闭象限代表，逐点插入与积分版本都不需对物理窗施加象限限制。
* [共同预测壳](../output/StressTensor/Affine/Shell/Bound.lean) 属于另一分支。`StressTensor.Affine.Shell.bounds` 直接给出同一临界原格上的逐模式界，使用 [Spin.shift](../output/StressTensor/Spin/Shift.lean) 与单个壳模式指示函数相配，恰好约去其严格正概率，不要求模式概率的统一下界。

## 平滑轨道

* [Readout](../output/StressTensor/Route/Polynomial/Readout.lean) 从同一耦合的指数读数 $L^2$ 收敛取对数，再用任意最近格点网格的平方误差估计，得到紧支磁窗对连续场读数的依测度收敛。
* [Convergence](../output/StressTensor/Route/Polynomial/Regular/Convergence.lean) 对有限测度建立空间积分的收敛准则。将每个空间点的偏差事件积分得到乘积测度上的收敛，再用平方矩界截断误差，推出空间积分在原概率空间上依测度收敛。
* [Regular](../output/StressTensor/Route/Polynomial/Regular.lean) 对任意固定 $t>0$ 及有界可测权重，给出反射双窗读数向同一耦合中连续双窗读数的收敛。四阶矩界来自已有的 `UniqueCFT.Sampling.readout_prod_sq_bound`，允许两个网格分别选点。该结果本身不处理 $t$ 随格距趋零的联合极限。
* [Seed](../output/StressTensor/Route/Polynomial/Regular/Seed.lean) 证明两次独立平移的权重非负、有界且总质量为一。[Window](../output/StressTensor/Route/Polynomial/Regular/Window.lean) 在每一原格自旋配置上把平滑窗精确改写为随机平移，[Displacement](../output/StressTensor/Route/Polynomial/Regular/Displacement.lean) 再交换空间与平移积分，得到 `Orbit.regular_eq_integral_placed`，并给出移动插入与自旋联合可测性及其逐格上界。上界中的原格定标随格距变化，不能直接用于统一取极限。
* [Fatou](../output/StressTensor/Route/Polynomial/Regular/Fatou.lean) 和 [Pairing](../output/StressTensor/Route/Polynomial/Regular/Pairing.lean) 补全平方矩界的极限闭包、有限族的连续运算与有界权重配对。配对收敛只需最终平方可积且有统一上界，极限取任意几乎处处等价的代表。

## 原格读数

* [Raw.Limit](../output/StressTensor/Probe/Raw/Limit.lean) 将两种一圈观测的极化收缩化为原格读数，再用已证的 `Lower.Window.exterior_limit` 送到连续极限。只假设磁见证、方差定标的全极限及相应插入满足 `Joint.StressAt`。内窗和两外磁窗之间有支撑间隙，磁窗可重叠，额外的三点系数不参与。
* [Raw.Main](../output/StressTensor/Probe/Raw/Main.lean) 用 `Probe.Detector` 的非零响应固定符号与磁单位。原格分母、原格读数均最终非零。`D.witness h hw hs A τ change lim` 保留单元自身的变化界和窗口极限两个前提，直接给出 `Unit.Cell.Witness`。该步骤使用已有的 `StressAt`，不能单独证明它。

## 固定比例

* [Width](../output/StressTensor/Probe/Coarse/Width.lean) 和 [Cover](../output/StressTensor/Probe/Coarse/Cover.lean) 允许宽度取任意固定奇数倍，随比例选择整数外盒，统一包住每个中心和每枚磁窗。[Fixed](../output/StressTensor/Probe/Coarse/Fixed.lean) 接受实截断及其整数上整，两个极限分开取。
* [Coarse.Main](../output/StressTensor/Probe/Coarse/Main.lean) 利用 `Affine.window_to_coarse`，从每个足够小固定宽比的极限推出主幂宽读数的 Cauchy 性。极限 $L$ 满足 $|F(h)-L|\le C h^\eta$，无需固定比例下的收敛速度。[Curry](../output/StressTensor/Probe/Coarse/Curry.lean) 用比两种截断指数都小的辅助幂次进行比较，证明先取原格半径趋于无穷再使比例趋于零时，任意正系数与任意 $(0,1)$ 内指数都给相同 $L$。[Common](../output/StressTensor/Probe/Coarse/Common.lean) 中的 `Fixed.exists_common` 集中给出全部指数与系数的结论。

## 核验

在 `output/` 下按导入次序执行 `./check StressTensor/<path>.lean`。[轨道核验](../output/StressTensor/Route/Polynomial/Verify.lean) 54 条、[共同壳核验](../output/StressTensor/Affine/Shell/Verify.lean) 8 条、[原格读数核验](../output/StressTensor/Probe/Raw/Verify.lean) 12 条和[固定比例核验](../output/StressTensor/Probe/Coarse/Verify.lean) 32 条均已通过，`#print axioms` 仅列出 `propext`、`Classical.choice` 和 `Quot.sound`。单文件检查不能代替强版主声明的完整核验。
