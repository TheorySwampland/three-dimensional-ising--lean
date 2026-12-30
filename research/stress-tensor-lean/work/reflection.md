# 联合反射正性与应力二点系数

取[原格及分离极限定义](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/QFTModel/Ising3D/QuantumFieldTheory/StressTensor/Definition/Separated.lean)。对任一 `h : HasSeparatedLimit ν z ℓ K`，导入 `StressTensor.Reflection.Main` 可用 `StressTensor.jointly_reflection_positive h` 和 `StressTensor.reflected_pairing_comm h u v`，无须磁场的任何额外假设。

* [Site](../output/StressTensor/Reflection/Site.lean) 证明一圈模板在时间镜像下的精确协变。含时间方向的面元改变符号及基点，四个邻面平均恢复中心。模板中心的时间坐标大于 1 时，对应配置函数只读严格正时间半空间。
* [Word](../output/StressTensor/Reflection/Word.lean) 将一组正时间插入写成格点上的连续函数。镜像一侧直接反射该侧的最近点，另一侧独立取最近点。半格并列不会影响所需的最近性。两组长度任意，可为空，同侧不同词可以共享点。
* [Main](../output/StressTensor/Reflection/Main.lean) 使用现成的 [Observable.pair_nonneg、pair_sum、pair_comm](../../nonzero-qft/output/NonGaussianQFT/Sliding/Pairing.lean) 和 `timeMirror`。对有限多项同取充分小格距，再对有限和取极限。[Gram](../output/StressTensor/Reflection/Gram.lean) 用二阶判别式得到反射 Cauchy–Schwarz 及非零测量给出的严格正性。

## 系数

[Positive](../output/StressTensor/Reflection/Positive.lean) 导出 `StressTensor.stress_coefficient_pos h htt h3 hd`，附加前提恰为 `HasStressTwoPoint ν z ℓ C K`、`HasMagneticThreePoint Δ K`、`0 < Δ`。时间 1 的应力取极化 $\operatorname{diag}(1,-1,0)$，另一组为时间 1、2 的两枚磁点，空间坐标均为零。镜像后三点公式给出的矩阵收缩为 1，配对非零。应力的镜像自配对则为 $C/32$。

* [Translate](../output/StressTensor/Reflection/Translate.lean) 用[模板支撑](../output/StressTensor/Contact/Template.lean)和 [SpinLocal.integral_translate](../../unique-cft-lean/output/UniqueCFT/Lattice/Mirror/Translate.lean) 证明任意有限混合格点矩的共同平移不变性。翻号对称性另给奇数磁点的读数严格为零。
* [Anchor](../output/StressTensor/Reflection/Anchor.lean) 先平移原格的两个应力点，再用题面二点的移动格点条款识别极限。两个最近格点之差未必是位移的最近格点。此处不需要主场性。

## 核验

在 `output/` 对每个文件单独执行 `./check StressTensor/Reflection/<name>.lean`。按 Site、Word、Main、Gram、Translate、Anchor、Positive、Verify 的顺序可复核，另需本单元 Template、Sampling、Contact.Template、TwoPoint.Geometry 的编译缓存。已全部通过严格单文件检查，[Verify](../output/StressTensor/Reflection/Verify.lean) 的 11 个结论所用公理均为 `propext`、`Classical.choice`、`Quot.sound`。以上结论没有构造分离极限或证明三点公式的系数。

## 磁点移位

[Spin.Shift](../output/StressTensor/Spin/Shift.lean) 的 `shift ν` 只需原格临界态。若位移至多为 $r$、外部支撑到起点的距离至少为 $R$、$1\leq r$ 且 $br\leq R$，则两点自旋之差与任意外部局部函数 $H$ 的期望乘积满足
$$
\bigl|\mathbb E[(s_x-s_y)H]\bigr|\leq C(r/R)^\zeta g_R\mathbb E|H|.
$$
[Prediction](../output/StressTensor/Spin/Shift/Prediction.lean) 将两个自旋替成同一壳上的预测。平移不改变远场磁荷，主项相消。取外部事件的指示函数并消去概率，[Record](../output/StressTensor/Spin/Shift/Record.lean) 的 `record_shift ν` 即给出逐条有限记录上的条件预测差界。[Verify](../output/StressTensor/Spin/Shift/Verify.lean) 检查六项结论。

## 旋转生成元

[Unitarity.Turn](../output/StressTensor/Unitarity/Turn.lean) 在任意径向能量的初级子空间上给出 `J`、`J_deriv`、`J_skew` 和 `J_XY`、`J_YZ`、`J_ZX`。上游 `turn` 的几何角度为参数的两倍，故零点导数为 $2J$。[Scalar](../output/StressTensor/Unitarity/Turn/Scalar.lean) 固定半径 $1/8$ 的第二个点，取第一点沿垂直方向移动 $8\tan t$，由径向核和逐线导数得每个矩阵元的双侧可微性。有限维性将此推广为向量可微性。再对 [Conjugate](../output/StressTensor/Unitarity/Turn/Conjugate.lean) 中的旋转共轭公式求导，得到交换子。[Verify](../output/StressTensor/Unitarity/Turn/Verify.lean) 检查十项结论。

## 有限分片

[Affine.Partition.Main](../output/StressTensor/Affine/Partition/Main.lean) 的 `translation l hl hl'` 处理速度 $s e_d$，`partition l hl hl'` 处理一般速度。取 $0<l\leq1$、固定中心 $o$，半径 $Ms$ 内任意有限点集上的速度可精确分成至多 $(16/l+3)^3 M^3$ 片。每片支撑半径严格小于 $ls/2$。只要原速度在半径 $(M+1)s$ 内每个分量的绝对值至多为 $Ls$、Lipschitz 常数至多为 $L$，每片就在全格满足同样的界，其中 $L$ 替换为 $(1+24/l)L$。

[Hat](../output/StressTensor/Affine/Partition/Hat.lean) 以相邻两项求和证明一维分片，[Weight](../output/StressTensor/Affine/Partition/Weight.lean) 取三维乘积，[Geometry](../output/StressTensor/Affine/Partition/Geometry.lean) 取格宽 $\lfloor ls/4\rfloor$ 并估计中心数。[Verify](../output/StressTensor/Affine/Partition/Verify.lean) 检查五项结论。以上所有检查均用本单元的 `./check`，公理依赖仅有三项标准公理。

### 中心计数

[Packing](../output/StressTensor/Affine/Partition/Packing.lean) 还控制每个任意平移球内的中心数。[Decay](../output/StressTensor/Affine/Partition/Decay.lean) 的 `Packed.sum` 对任意第二中心 $p$、$L,N\geq 0$ 给出
$$
\sum_{x\in J}(1+L+|x-p|/s)^{-N-6}\le C\,\texttt{sumConstant}\,(1+L)^{-N}.
$$
[Centered](../output/StressTensor/Affine/Partition/Centered.lean) 的 `affine` 用这个计数对 $v(i)=A(i-o)$ 分片。若逐项 $|A_{ij}|\le B$，中心 $x$ 的分片逐分量受 $HB(|x-o|+s)$ 控制，Lipschitz 常数至多为 $HB(|x-o|/s+1)$。一般版本 `centered` 包括任意 $|v|\le Bs$ 的常速度。[Verify](../output/StressTensor/Affine/Partition/Verify.lean) 已扩展到十项结论，公理依赖仍只有标准三项。

[Support](../output/StressTensor/Affine/Partition/Support.lean) 的 `centered_support` 另外保证每片在原速度为零的位置仍为零，适用于边界附近的紧支速度。[独立核验](../output/StressTensor/Affine/Partition/Support/Verify.lean) 只用三项标准公理。

## 观测列

[Local.Activate.Level](../output/StressTensor/Local/Activate/Level.lean) 对任意次序证明两剂量的精度升级仅发生在指定单元所在的球内，两个振幅在较大格宽 $t$ 的单位下均有一致正下界，平方剂量上界为 27。[Geometry](../output/StressTensor/Local/Activate/Geometry.lean) 取 $d=\lfloor R/64\rfloor$，用内半径 $t$、外半径 $8d$ 的观测环。[Screen](../output/StressTensor/Local/Activate/Screen.lean) 的 `screened ν N` 对任何自然数 $N$ 给出 $C(t/R)^N$ 的屏蔽误差，不要求强版见证。

[Score](../output/StressTensor/Local/Activate/Score.lean) 从 `Affine.Norm.GlobalBound ν 27` 得到按实际观测律计算的 $C(R/t)^4$ 分数界。[Column](../output/StressTensor/Local/Activate/Column.lean) 的 `of_score ν A` 与 8 次屏蔽误差结合，给出整列对任意有符号外测的 $B(t/R)^4\mathbb E|G|$ 上界。[Main](../output/StressTensor/Local/Activate/Main.lean) 的 `exists_column ν A` 使用 [Norm.global_bound](../output/StressTensor/Affine/Norm/Main.lean) 消去全域分数界前提。所得 `ColumnBound ν A` 对完整的 `Admissible` 范围成立。

[Coarse](../output/StressTensor/Local/Activate/Coarse.lean) 另有无条件的有限域粗界。给定 $b_i^2\le A$、$|u_i^d|\le B$，原始报告上分数的二阶范数至多为 $3B\sqrt{|D|A}$。[Verify](../output/StressTensor/Local/Activate/Verify.lean) 的八项结论只用三项标准公理。

## 物理投影

[Local.Support.Main](../output/StressTensor/Local/Support/Main.lean) 的 `approx hM v ε hε` 给任意物理 $L^2$ 向量一个固定实 Schwartz 测试，支撑严格落入半径 $M$ 的开立方。所有充分大的整数 $s$ 上，$v$ 的观测网格投影与该测试的归一化采样相距至多 $\varepsilon$。

[Shell](../output/StressTensor/Local/Support/Shell.lean) 通过立方边界零测和控制收敛处理边界层的平方质量。[Project](../output/StressTensor/Local/Support/Project.lean) 用投影的伴随恒等式消去边界层之外的误差，允许完整的向下取整格点单元跨出立方一个格距。最后结合 Schwartz 稠密性和 [Fourier.lift_tendsto](../output/StressTensor/Local/Fourier/Lift.lean)。

[Bound](../output/StressTensor/Local/Support/Bound.lean) 从同一 `Affine.Norm.GlobalBound ν 27` 得到给定整数半径 $M$ 的全格观测掩膜统一二阶范数界，特别包含实际报告与标准高斯两种情形。所需前提取 `Affine.Norm.global_bound ν (by norm_num : (0:ℝ)<27)`。

### 变动域

[Domain](../output/StressTensor/Local/Support/Domain.lean) 的 `Fits s D R` 要求 $D_n$ 的物理半径由 $R-\delta$ 和 $R+\delta$ 两个立方夹住，任意 $\delta>0$ 时均最终满足。格点坐标的物理单位为 $s_n^{-1}$。若 $s_n\to\infty$、$a_n s_n\to h>0$，则 `fits_physical` 给出 $D_n=\operatorname{box}(\lfloor C/a_n\rfloor)$、$R=C/h$ 的特例。

[Clip](../output/StressTensor/Local/Support/Clip.lean) 将截断误差控制在同一边界层。[Moving](../output/StressTensor/Local/Support/Moving.lean) 的 `moving_approx` 取固定内部测试，对所有充分大的 $n$ 控制嵌入再投影与该测试在 $D_n$ 上采样的差。其参数要求 $D_n\subseteq\operatorname{Box}(s_n,L)$ 和 $R\le L$。`moving_limit` 将物理空间中的正交投影强收敛到开立方截断 $1_{\{\|x\|< R\}}v$。[Fixed](../output/StressTensor/Local/Support/Fixed.lean) 另给变动输入向量、范数、固定立方的特例和范数平方的积分公式。[Verify](../output/StressTensor/Local/Support/Verify.lean) 的十七项结论只用三项标准公理。

## 原格实验

[Experiment.Sum](../output/StressTensor/Experiment/Sum.lean) 证明任意磁阶、任意紧支磁测试下，有限格距实验对张量窗口线性。先用原格读数的有限支撑和磁积的连续性证明逐点乘积可积，再把积分写为张量上的线性映射。紧支张量窗口只激活有限个格点，因而可交换有限和与格点求和。

* `raw_sum ν z hf s M ha F hF` 处理任意有限长度，`raw_finsetSum` 处理一般有限指标集。
* `raw_sub ν z hf s M ha hG hH c` 处理 $G-cH$，另有 `raw_add` 和 `raw_smul`。不要求分离或磁场极限。
* [Verify](../output/StressTensor/Experiment/Sum/Verify.lean) 的七项结论只用三项标准公理。
