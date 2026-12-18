# 位移的 Taylor 余项

[主入口](Final.lean) · [局部性传递](Main.lean) · [局部估计](Local.lean) · [壳层恢复](Recovery.lean) · [总和](Grid.lean) · [公理检查](Verify.lean)

`Ward.Remainder.quadratic_vanishes h hf hR hv` 和 `Ward.Remainder.remainder_vanishes h hf hR hv` 分别给出 [Cancellation](../Balance.lean) 的最后两项。输入为磁场见证、磁窗紧支、$R\ge 16$ 及速度支撑包含于半径 $R/16$ 的盒内。[原始局部性](../../Affine/Locality/Main.lean)已经接入。`eventually_vanishes h hf hv` 对任意紧支速度与任意紧支磁窗族，给出所有充分大 $R$ 上的两项消去。可用 [test_box](../Quadratic/Assembly.lean) 统一选大盒。两次极限的顺序为固定物理格宽 $h$ 先令格距 $a\downarrow0$，再令 $h\downarrow0$。

## 读数

令 $s$ 为接近 $h/a$ 的奇数格宽，$M=h^{-\omega}$。相同的自旋和噪声上，[截断](Basic.lean)将完整读数限制在观测盒和半径 $\lfloor sM\rfloor$ 的局部盒的交集。[尾差](../Quadratic/Tail.lean)在二次范数中为 $O(h^4)$。[速度和标量增益](Local.lean)各用一次全域得分估计，得到任意揭示掩码下 $O(M^{n+4}(as)^n)$ 的界，其中二次速度取 $n=1$，更高余项取 $n=2$。同一界适用于[中心化读数](Moment.lean)及其自旋条件均值。

## 磁腿

取去除半径 $N=b\lfloor sM\rfloor$，其中 $b$ 为[混合增益](../../Affine/Exchange/Gain.lean)的分离倍数。[去掉近窗](../DifferenceBound.lean)使带噪磁读数积改变至多 $O((aN)^{9/4})$。剩下的读数积与截断单元的噪声相互独立，先把仪器噪声精确积分掉，再按半径倍增比较纯自旋磁窗。每一层 $k\mapsto2k$ 的配对代价至多为局部读数范数乘以
$$
C(N/k)^e(ak)^{9/4}=C(aN)^e(ak)^{9/4-e}.
$$
在 $ak>1$ 处用统一质量上界终止。[几何求和](Dyadic.lean)对 $0<e<9/4$ 一致有界。

## 消去

[远端估计](Far.lean)用中心反演奇性给二次项 $e=\min(p+1,17/8)$，更高项取 $e=p$，其中 $1<p<3/2$。观测盒边缘截断的单元在速度支撑外为零。[重新锚定](../Cover.lean)保留所有有效中心，包括中心在原盒外的最后一层。两条支路都满足 $n+e>3$。取充分小的 $\omega>0$，用[幂估计](Power.lean)和[中心体积上界](Grid.lean)，得到总和的上界
$$
C_R\left(h+h^{n+e-3-\omega(n+4+e)}\right).
$$
[收敛](Convergence.lean)不要求磁窗分离。

## 核验

从 `output/` 通过 `./check StressTensor/Ward/Remainder/<name>.lean` 逐模块编译。先查 `Basic`、`Dyadic`、`Recovery`、`Moment`、`Local`，接 `Far → Center → Power → Grid → Convergence → Main → Final → Verify`。十四项入口的公理依赖均为 `propext`、`Classical.choice`、`Quot.sound`。
