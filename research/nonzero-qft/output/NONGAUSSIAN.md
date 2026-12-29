# 三维临界 Ising 场的非高斯子列

[主证明](NonGaussianQFT/Challenge.lean)同时给出 [B](https://github.com/ACACIA0047/constructive-qft--comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Challenge.lean#L16-L19) 和[任意归一化探针的辅助命题](https://github.com/ACACIA0047/constructive-qft--comparator/blob/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit/Auxiliary/NonGaussianity.lean)。两个声明均没有额外假设。题面、临界点和场空间沿用[命题 A](README.md)的固定版本。构建所需的库和移植代码见[依赖说明](SETUP.md)。

## 结论

对每个临界自由态 $ν$，存在严格递增的正整数列 $N_j$。在网格 $a_j=1/N_j$ 上，按固定紧支撑探针的标准差归一化，场律弱收敛到非零标量 OS 场的律 $μ$，所有混合矩都收敛到 $μ$ 的相应矩。极限居中，固定探针的四阶矩严格小于其二阶矩平方的三倍。还存在四个两两分离闭支撑的实 Schwartz 测试函数，均有紧支撑，使其联合四阶累积量非零。

对任意非负、非零的实 Schwartz 归一化探针 $p$，同一网格列上也存在非高斯极限。更换探针只使场乘以一个正实数。见证非高斯性的测试函数可以与 $p$ 不同。这里的量词是存在子列，未证明极限唯一、全网格收敛、尺度协变或共形协变。

以下声明都在命名空间 `ConstructiveQFT.Model.Ising3D.ScalingLimit` 中。两个 Comparator 配置分别查询后两条。

```lean
theorem CriticalState.exists_fourthTangent (ν : CriticalState) :
    ∃ (N : ℕ → ℕ) (μ : FieldLaw), FourthTangent ν N μ

theorem exists_non_gaussian_qft_limit :
    ∃ (ν : CriticalState) (μ : FieldLaw), IsQFTTangent ν μ ∧ HasSeparatedConnectedMoment μ

theorem Auxiliary.NonGaussianity.exists_nonGaussian_tangent (ν : CriticalState)
    (p : NormalizationProbe) :
    ∃ (a : ℕ → ℝ) (μ : FieldLaw), IsProbeTangent ν p a μ ∧ HasNonGaussianMarginal μ
```

[FourthTangent](NonGaussianQFT/Detection.lean)记录共同子列、探针极限及矩收敛、OS 结论、严格四阶矩亏损和分离四点见证。[FourthTangent.forall_probe](NonGaussianQFT/Reduction.lean)保留这条序列，对给定探针给出对应的场律。

## 两个格点估计

令 $G(x)=\mathbb E_ν[σ_0σ_x]$，$Q_r=[-r,r]^3\cap\mathbb Z^3$，$χ(r)=\sum_{x\in Q_r}G(x)$。两条估计的 Lean 定义见 [Lattice](NonGaussianQFT/Lattice.lean)。

* [CriticalState.hasFourthCumulantBound](NonGaussianQFT/Power.lean) 对任意有限集 $S$ 和在 $S$ 上非负的权重 $f$ 成立。写 $Y=\sum_{x\in S}f_xσ_x$、$V=\mathbb E_ν Y^2$，则

    $V^4\le 9\left(\sum_{x\in S} f_x^2\right)^2\left(\sum_{x,y\in S} G(y-x)^2\right)\left(3V^2-\mathbb E_ν Y^4\right).$$

* [CriticalState.hasSupervolumeSusceptibility](NonGaussianQFT/Growth.lean) 给出某个 $0<δ<1$，使得 $χ(r)^2/r^{3+δ}$ 在正整数上无界。Lean 的定义允许自然数 $r=0$，此时该商定义为零，不影响无界性。这个命题只要求存在增长快的尺度。

### 四阶矩

[有限图展开](NonGaussianQFT/Current/Expansion.lean)将每条边的电流归入零、奇数和正偶数三类。对应权重为 $1,\sinh J,\cosh J-1$。同一条已占据边上，两种颜色同时翻转奇偶性保留合并权重。[换色引理](NonGaussianQFT/Current/Switch.lean)允许指定一组不参与翻转的边。

两对源和各自的无源颜色形成两次独立试验。在一个公共访问点将四条臂重新配对。[逐层探查](NonGaussianQFT/Current/Explore.lean)在第一次触及目标时停止，重放探查只需读取被保护的边。三个搭档中至少两个可行。[公共访问点换色](NonGaussianQFT/Current/Hit.lean)、[无源颜色代价](NonGaussianQFT/Current/Cost.lean)和[两点访问上界](NonGaussianQFT/Current/Visit.lean)一起给出所需二阶矩估计。[有限图结论](NonGaussianQFT/Current/Fourth.lean)包含标签重合、分量不连通和零方差的情形。[Thermodynamic](NonGaussianQFT/Thermodynamic.lean)将估计传到临界自由态。

### 易感率增长

这一部分在格点上比较逆协方差能量。对有限支撑实函数 $v$，定义

$$E(v)=\sup_{u\text{ 有限支撑}}\{2\langle u,v\rangle-\langle u,Gu\rangle\}.$$

1. [镜面比较](NonGaussianQFT/Mirror/MMS.lean)和[滑动红外界](NonGaussianQFT/Sliding/Actual.lean)给出 $χ(R)/R^2\le Cχ(r)/r^2$，其中 $1\le r\le R$。在协方差中加入指数衰减，利用坐标方向的 Hankel 正性和八个平移盒的差分测试得到谱下界。由 Parseval 等式并移除衰减，[Fourier.Energy](NonGaussianQFT/Fourier/Energy.lean)证明 $E(v)\le C(\|v\|_2^2+r^2\|\nabla v\|_2^2)/χ(r)$。
2. 从 [Ding–Song–Sun 估计的二阶变分](NonGaussianQFT/Deletion/DSS.lean)出发，[逐边恢复](NonGaussianQFT/Deletion/Finite.lean)时只调整一个被删端点的系数。由此得到[任意有限域的变分下界](NonGaussianQFT/Deletion/Dual.lean)。删除分隔内外的立方表面，在表面附近构造试探势，得到 $χ(r)/r\le Cχ(R)/R$ 和 $G(r e_1)\asymp χ(r)/r^3$。[Surface](NonGaussianQFT/Scale/Surface.lean) · [Ratio](NonGaussianQFT/Scale/Ratio.lean)
3. 在对称有限盒内沿格点镜面折叠一个无源电流。记 $A$ 为连接到镜面的点，$H$ 为开正半盒，$θ$ 为反射。[恒等式](NonGaussianQFT/Fold/Identity.lean)给出 $\mathbb E G_{H\setminus A}(x,y)=G(x,y)-G(x,θy)$，此式两边均取有限盒核。对普通双电流与折叠电流披露同一组标记分量，[比较外部配分函数](NonGaussianQFT/Fold/Compare.lean)并[移动远端点](NonGaussianQFT/Fold/Move.lean)。
4. 假设增长结论失败。[壳层估计](NonGaussianQFT/Grid/Tight.lean)使普通双电流中接触有限标记的分量在盒耗尽时保持紧性。[一层收缩](NonGaussianQFT/Annulus/Contraction.lean)只在一段同心壳层的后半段使用。每加入一层，避标权重至少保留一半，故[移动误差](NonGaussianQFT/Annulus/Transport.lean)在归纳中可以相对于剩余权重控制。[Iteration](NonGaussianQFT/Annulus/Iteration.lean) 和 [Tail](NonGaussianQFT/Annulus/Tail.lean)证明附着点周围截断质量的前缀和偏低的概率随层数指数衰减。
5. 用一组平方帐篷函数在附着点上修正一个平移的帐篷函数。早期层使用全部相关点，后期层只保留此前质量偏低的点。[饱和引理](NonGaussianQFT/Cutoff/Saturation.lean)保证删掉的贡献不会破坏覆盖。[跨尺度能量估计](NonGaussianQFT/Cutoff/Orthogonal.lean)控制不同层的交叉项。[Estimate](NonGaussianQFT/Cutoff/Estimate.lean)给出在适当的历史低记录上，平均修正能量相对于 $s^3/χ(s)$ 可以任意小。
6. 另一方面，[帐篷函数的精确细分](NonGaussianQFT/Energy/TentRefinement.lean)和[两次细分的能量比较](NonGaussianQFT/Energy/Rigidity.lean)迫使一定距离外的两个帐篷函数有量级不小的逆协方差交叉项。[逆反射不等式](NonGaussianQFT/Energy/InverseReflection.lean)和折叠恒等式把小修正能量转成该交叉项的上界。[Obstacle](NonGaussianQFT/Energy/Obstacle.lean)由此排除小代价修正。[低记录选取](NonGaussianQFT/Scale/Low.lean)使这两项要求落在同一偶整数半径上，得到矛盾。

## 从格点到分离支撑

[RecordScale](NonGaussianQFT/RecordScale.lean)在 $χ(r)^2/r^{3+δ}$ 的历史高记录中选取兼有 A 所需过去、未来尺度控制的序列。[Bubble](NonGaussianQFT/Bubble.lean)给出 $\sum_{x\in Q_N}G(x)^2\le Cχ(N)^2/N^3$。[Binder](NonGaussianQFT/Binder.lean)将四阶估计用于归一化的紧支撑探针，得到一致正的四阶亏损。[Detection](NonGaussianQFT/Detection.lean)沿这些尺度抽取保持该亏损的子列，调用 A 的紧性、无对角质量、旋转和 OS 证明。

若所有分离四点测试都满足 Wick 等式，逐点光滑化和无对角质量将把等式推广到同一探针的四次插入，与严格亏损矛盾。[Separation](NonGaussianQFT/Separation.lean)给出四个分离测试，[Connected](NonGaussianQFT/Connected.lean)直接展开题面的集合分拆定义。[ProbeTransfer](NonGaussianQFT/ProbeTransfer.lean)证明任意归一化探针在极限中的方差严格为正。[GaussianMoment](NonGaussianQFT/GaussianMoment.lean)从高斯矩递推排除所有高斯律，包括零方差情形。

## 核验

从本目录运行下列命令。需要恢复依赖时参阅 [SETUP](SETUP.md)。在 Linux 并已配置 bubblewrap 时，去掉下列两条 Comparator 命令中的 `--inadvisably-no-sandbox`。

```sh
lake build NonGaussianQFT
printf '%s\n' 'import NonGaussianQFT' \
  'open ConstructiveQFT.Model.Ising3D.ScalingLimit' \
  '#print axioms exists_non_gaussian_qft_limit' \
  '#print axioms Auxiliary.NonGaussianity.exists_nonGaussian_tangent' \
  | lake env lean --stdin
lake comparator --config comparator-b.json --inadvisably-no-sandbox
lake comparator --config comparator-marginal.json --inadvisably-no-sandbox
```

两条声明的 `#print axioms` 均只列出 `propext`、`Classical.choice`、`Quot.sound`。配置由题面提交的 `comparator-config` 命令按 `NonGaussianQFT` 和 `NonGaussianLimit` 两个登记名生成。题面模块和解答模块使用相同的定理全名，分别构建，解答不导入含待证声明的模块。
