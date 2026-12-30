# 真实仿射单元的双网比较

[有限格分数](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261211-conformal-locality/choice/drift/finite.md) · [窗口换格](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261211-conformal-locality/choice/drift/window.md) · [固定单位](https://github.com/TheorySwampland/research-atlas-cache/blob/main/problem/0013-three-dimensional-ising-limit/attempt/20261212-ising-trace-ward/unit.md) · [Lean 入口](../output/StressTensor/Affine/Exchange/Uniform.lean)

## 结论

命名空间为 `StressTensor.Affine.Exchange`。`uniform ν` 和 `uniform_cut ν` 对给定临界态选出两个正指数 $\eta,\kappa$，同时适用于所有实矩阵 $A$ 和支撑在 $\|x\|<1/8$ 的实 Schwartz 窗 $\rho$。对于 [Admissible](../output/StressTensor/Affine/Estimate.lean) 的正奇数宽度 $s\le t\le 3s$、截断倍数 $M,L$ 及任意读出 $G$，只要 $G$ 由 $\|i/R\|>1/2$ 的有限格点决定，两次截断窗配对之差的绝对值至多

$$B\left[(t/R)^\eta+(R/t)^3(M^{-N}+L^{-N})+(R/t)^4s^{-\kappa}\right]\mathbb E_\nu|G|.$$

每个非负整数 $N$ 独立选取有限常数、宽度下界和相对宽度上界。[完整定义](../output/StressTensor/Affine/Comparison.lean)中 `FullComparison` 使用同一计算盒并去掉中间的截断损失，`CutComparison` 则保留两次独立选择的实际截断。[原格读数](../output/StressTensor/Affine/Readout.lean)含 $s^{-3}$ 单元归一化。此处解决有限宽度比较，主命题所需的应力插入存在、定标符号和连续极限还须由下游构造给出。

## 证明路径

1. [Finite](../output/StressTensor/Affine/Exchange/Finite.lean) 复用优先顺序增量和双差分，将换格与换精度拆为两张表。换格共用旧强度和独立偏移，换精度使用同网格，从弱到强插值，另保留精度列。[Anchor](../output/StressTensor/Affine/Exchange/Anchor.lean) 对与计算域相交的边界格胞同样重标。[Order](../output/StressTensor/Affine/Exchange/Order.lean) 处理两种强度次序及外测配对。
2. [Restrict](../output/StressTensor/Affine/Exchange/Restrict.lean) 证明较大格上的均匀优先顺序限制到任意嵌入子集后仍均匀。[Include](../output/StressTensor/Affine/Exchange/Include.lean) 给出标签与掩膜的限制。[Spatial](../output/StressTensor/Affine/Exchange/Spatial.lean) 通过 [Locality.Estimates](../output/StressTensor/Affine/Locality/Estimate.lean) 证明两中心衰减和缩域差。帧不必同向，[frames](../output/StressTensor/Affine/Exchange/Main.lean) 给出两张任意有限帧的同一上界。
3. [Motion](../output/StressTensor/Affine/Exchange/Motion.lean) 按各格心使用速度。设 $v_x(i)=A(i-x)$，则 $\rho_x v_x-\rho_y v_y=(\rho_x-\rho_y)v_y+\rho_x A(y-x)$。因此只剩一次两格心间的常平移。实际计算域为半宽 $\lfloor R/4\rfloor$ 的盒。[Radius](../output/StressTensor/Affine/Exchange/Radius.lean) 选整数 $k$，保留相对位移不超过 $kt$ 的行，改用以列中心为心、半宽 $4kt$ 的计算盒。
4. [Gain](../output/StressTensor/Affine/Exchange/Gain.lean) 由既有临界格点估计取得 $1<p<3/2$。窗的一次 Taylor 项关于列中心反演为奇，在自旋翻号下为偶，多得一幂。二次余项只需普通偶界。[Slice](../output/StressTensor/Affine/Exchange/Slice.lean) 把十二次幂的局域界分配给相对位移和截断半径，[Tail](../output/StressTensor/Affine/Exchange/Tail.lean) 在实际位移网格逐层求和。归一化后每列代价为 $O((t/R)^{p+2})$，列数为 $O((R/t)^3)$，故 $\eta=p-1>0$。
5. [Aggregate](../output/StressTensor/Affine/Exchange/Aggregate.lean) 合并近距、远距、常平移与[精度列](../output/StressTensor/Local/Activate/Main.lean)。[Split](../output/StressTensor/Affine/Exchange/Split.lean) 在 $R/t\le s^\delta$ 使用[小盒平移估计](../output/StressTensor/Affine/Translation/Mixed.lean)，取 $4\delta$ 不大于其衰减指数。较大盒上直接使用 [Rough](../output/StressTensor/Affine/Truncate.lean) 的三次幂上界。两个区域都得到四次幂平移误差。
6. [Full](../output/StressTensor/Affine/Exchange/Full.lean) 组合上述步骤，[Main](../output/StressTensor/Affine/Exchange/Main.lean) 以实际局域估计消去剩余分析前提。[Uniform](../output/StressTensor/Affine/Exchange/Uniform.lean) 把正指数选择移到窗口与矩阵之前。下游可用 [CutComparison.window](../output/StressTensor/Affine/Window.lean) 代入磁见证。

## 复核

从本单元 `output/` 执行 `./check StressTensor/Affine/Exchange/<name>.lean`。按源码导入顺序复用上游单模块缓存，最近调整的求和与平移接口已沿 Error、Aggregate、Volume、Split、Full、Main、Uniform、Verify 依次复查。[Verify](../output/StressTensor/Affine/Exchange/Verify.lean) 的九项声明只报告 `propext`、`Classical.choice`、`Quot.sound`。此支未执行正式 Comparator。

已核对 [QFT 仓库清单](https://github.com/ACACIA0047/constructive-qft--comparator/blob/main/REPOSITORY.yaml) 与 [Atlas 仓库清单](https://github.com/ACACIA0047/research-atlas-comparator/blob/main/REPOSITORY.yaml)。直接复用 [UniqueCFT 的优先顺序](../../unique-cft-lean/output/UniqueCFT/Observation/Priority.lean)、[空间求和](../../unique-cft-lean/output/UniqueCFT/Lattice/Report/Arc/Separation/Summable.lean)、[偶性及密度比](../../unique-cft-lean/output/UniqueCFT/Lattice/Mixing/Ratio.lean)、[严格幂界](../../unique-cft-lean/output/UniqueCFT/Lattice/BubbleFinal.lean)、Ising I 的原格半径引理和 mathlib 的微分与有限平均。
