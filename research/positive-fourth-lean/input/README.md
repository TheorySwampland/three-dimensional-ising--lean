# 目标与原文范围

Owner 的数学目标原文为「对同一个非零 OS 极限场律，证明每个非负非零实 Schwartz 测试的四阶累积量严格为负，量词是同一子列、同一极限律、逐测试严格，不要求统一正缺口。」

按 [Stronger Fourth Moment](review.md)，对每个三维临界自由态 $ν$，在固定探针定标下求严格递增正整数半径列 $N_j$ 和非零 OS 律 $μ$。沿 $a_j=1/N_j$，弱收敛与全部混合矩收敛的极限同为 $μ$，且

$$
\forall f\in\mathcal S(\mathbb R^3,\mathbb R),\quad
f\ge 0,\ f\ne 0\ \Longrightarrow\quad
\int \omega(f)^4\,d\mu-3\left(\int \omega(f)^2\,d\mu\right)^2<0.
$$

$μ$ 中心化。每个归一化探针可换一次正场单位，更换被测试的 $f$ 时保持律和半径不动。这里没有带符号测试的全称结论。

## 手稿

[原稿](paper/ising.tex)来自 [research-atlas-cache@b70dac2](https://github.com/TheorySwampland/research-atlas-cache/tree/b70dac2fe7f9283ad3f8e57bc2a0a178a962e002/problem/0013-three-dimensional-ising-limit/attempt/20261211-critical-magnetic-path/paper)，[Git 对象表](paper.tree)记录所存原件。它是核对范围的研究稿，手稿中的论证不充当公理。

* [statement.tex 第 16–25 行](paper/statement.tex#L16-L25)的 `thm:field` 以给定非负非零 Schwartz 探针的标准差定标，要求二幂子列、全部非负非零测试和四个非负分离测试的严格性。定理后另叙二幂指标的正下密度。Owner 本项不要求二幂半径、下密度或 `thm:power` 的全距离逐点下界。
* [field.tex](paper/field.tex) 的 `eq:detect`、`eq:witness` 与第 37 行的小窗论证对应逐测试严格性。第 39–45 行另证分离见证。[fourth.tex](paper/fourth.tex) 的 `eq:finite` 允许任意访问权，现有 Lean 证明给出本项所需的有限支撑不除法形式。
* 评估来自 research-task 的 [task/research-swarm/lean/review/](https://github.com/ACACIA0047/research-task/tree/63040a0ee41b30879149d1ea05e1a364a93a32ee/task/research-swarm/lean/review)，读取时 [partial-lattice.md](https://github.com/ACACIA0047/research-task/blob/main/task/research-swarm/archive/lean/review/partial-lattice.md) 的 SHA-256 为 `625ab332e6bffaf7dab3f93eb21e7a29e31ace886c1b5ba4f5a0963f41456186`，[upstream.md](https://github.com/ACACIA0047/research-task/blob/main/task/research-swarm/archive/lean/review/upstream.md) 为 `61e75796d244eafd68ecc8ffda6acd00d3699314961c2f0b0cac18743d912866`。评估提供方案，实际核验以 Lean 为准。

## 固定输入

[同仓 d683008](https://github.com/TheorySwampland/three-dimensional-ising--lean/tree/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output)的 `output` 树为 `9d687af16f8c8f0f916eea3874adf0326449415b`。[题面与定义](https://github.com/ACACIA0047/constructive-qft--comparator/tree/3cb1ac6f220125060ea5463d13f57245c1469758/lean/ConstructiveQFT/Model/Ising3D/ScalingLimit)保持原状。A、B 和非高斯边缘原命题的量词均不足以直接推出逐测试的严格性。使用底层估计与同列抽取接口。详见 [Lake 锁文件](../output/lake-manifest.json)。

参阅[上游核对](UPSTREAM.md)与[依赖、许可文件和 SHA-256](dependency.json)。
