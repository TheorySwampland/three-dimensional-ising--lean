# 分离双磁窗

[入口](Main.lean) `fixes_projection D M hL hℓ hT` 证明原磁表示中的应力投影固定每一对分离磁窗作用在真空上所得的向量。[定义](Basic.lean) `FixesSeparated` 对两次 `Plane.Product` 的实际图逐次量化。两个窗的闭支撑分别落入闭包相离的开球。实际投影的共同楔提升由 [`P_lifts`](../Generation/Motion.lean) 提供，中心化的非零读数由[应力三点函数](../Generation/Readout/Main.lean)提供。

## 同时分解

固定两个不同的平面点 $x,y$。令 $Y_{xy}(t)$ 为两窗缩到这两个点后在正热时间 $t$ 的[极限向量](Point/Main.lean)。[共同提升](Lift/Main.lean)把 $P Y_{xy}(t)$ 写成同一列局域读数的热像极限。[翻号平均](EvenSequence.lean)分别保留实部和虚部的偶分量。

[两处局域律的比较](Tensor/Basic.lean)给出真实联合律与边缘积律之间的双向估计。[分解](Split.lean)由此可分别取两端的平均和中心化部分。两端同时中心化时，[最低磁层](Radial/Main.lean)各贡献一次 $\Delta$。仅一端中心化时，保留整个 $2\Delta$ 能层。两个截断都只在所保留的能层之上使用正谱隙。[余量界](Approximation.lean)与[截断代价估计](Rate.lean)保证任一固定正热时间下余项趋零。

[系数](Sequence.lean)在选择观察时间之前取定。[有限维像的闭性](Finite/Limit.lean)作用于所有正时间上的逐点收敛，所以[极限分解](Coefficient.lean)只需一组系数。对未截断的原窗，[各端均值为零](Disc.lean)，[只剩双磁主项](DiscLimit.lean)。中心化的非零读数保证该项的归一化系数非零。于是[投影分解](Projection.lean)对所有 $t>0$ 同时成立，
$$
P Y_{xy}(t)=a Y_{xy}(t)+S_x(b,t)+S_y(c,t)+d\Omega.
$$
这里 $S_x$ 是[单端向量](Mode.lean)，$b,c$ 各由 $2\Delta$ 能层中的一对实向量组成。

## 排除单端贡献

先[减去真空分量](Finite/Vacuum.lean)。每个向量乘以 $t^{2\Delta}$ 后，来自不同端点的单端向量[交叉内积趋零](Decay/Main.lean)。[点对与单端、共享一个端点的不同点对](Cross.lean)也满足这一结论。同一端点的[归一化 Gram 矩阵](Diagonal/Main.lean)与正热时间无关。

固定 $x$，比较 $(x,y)$ 和 $(x,z)$ 的投影分解。由 $P^*=P=P^2$，两分解在 $x$ 处的单端贡献具有[趋零的归一化交叉内积](Finite/Projection.lean)。非零贡献对应的系数线性无关，因此例外伙伴的数量至多为实参数空间的维数。两种次序都避开例外伙伴的点对[稠密](Finite/Geometry.lean)。在这些点对上，幂等性和中心化非零读数迫使 $a=1$。[连续性](Finite/Main.lean)把固定等式延拓到所有互异点对。

## 回到原窗

[紧支上的一致估计](Window/Recovery.lean)允许两个缩窗指标独立趋于无穷。对任意测试向量 $z$，用 $P^*z-z$ 检验正时间点对，再由两窗平均得到正时间的原窗等式。最后用热半群在零处的强连续性，得到 [`fixes_separated`](Fix.lean)。
