### Stronger Fourth Moment

**优先考虑的新增形式化目标。** [statement.tex][bstatement] 与 [field.tex][bfield] 的原稿给出更强的测试量词。若要增加已核验的数学内容，这项比重复包装 A、B 更值得评估。预计净增 1.5–4 千行，约 0.15%–0.4%，可以直接复用 A、B，不依赖 C 或 Atlas 适配。此为待核验方案，尚未启动。

* **已证。** `NonGaussianLimit` 对任意给定的归一化探针 $p$，给出某条子列及极限律，在某个可能与 $p$ 不同的实测试上有非高斯边缘。内部的 `FourthTangent.forall_probe` 还允许换 $p$ 时保留半径列，但场律可随单位改变。`FourthTangent.deficit` 明确给出严格负第四累积量的测试为 `selectionProbe.test`。
* **拟证。** 对每个临界自由态，先在固定 `selectionProbe` 单位下一次选定半径列与非零 OS 极限律 $\mu$，使**同一条场律**满足

    $$
    \forall f\in\mathcal S(\mathbb R^3,\mathbb R),\quad
    f\ge0,\ f\ne0\ \Longrightarrow\quad
    \int\omega(f)^4\,d\mu-3\left(\int\omega(f)^2\,d\mu\right)^2<0.
    $$

    第四累积量离零的距离可依赖 $f$。换任意探针时只作正倍数缩放，保留此性质。这里不要求二幂半径和原稿的正下密度，也不扩展到有正负号的测试。
* **必须多保留的证据。** 在 [Detection.lean][detection] 的 `exists_fourthTangent_of_lattice_bounds` 中，把 [Bubble.lean][bubble] 给的选列估计 $B_N=\sum_{x\in Q_N}G(x)^2\le C\chi_N^2/N^3$ 随子列抽取保留下来，$C$ 与测试无关。保留严格递增正整数半径、同一场律的全部混合矩收敛和 OS 见证。现有 `FourthTangent` 没有导出这条泡界，另作一个加强的存在性定理即可。无需证明全尺度泡界。
* **由一个窗到全部窗。** 先取非零非负光滑紧支撑测试 $h$，支撑平移后落在半径小于 $1/2$ 的立方盒内。极限矩平移不变，故可先平移再证。按 [Binder.lean][binder] 取同一归一化下的格点权重 $w_x$。由 [SelectionContact.lean][selcontact] 得 $(\sum w_x^2)\chi_N\le C_h$，配对泡和至多是 $O(N^3 B_N)=O(\chi_N^2)$。所以 [HasFourthCumulantBound][bound] 中乘在第四亏损前的系数有统一上界。左端是二阶矩的四次方，由 [probe_secondMoment_pos][pt] 和矩收敛最终有正下界，故 $\kappa_4(h)<0$。对一般 $f$ 取 $0\le h\le f$ 的非零小窗，从 [deficit_eq][pairing] 的四点符号推得 $-\kappa_4(f)\ge-\kappa_4(h)$，需补有限盒到自由态、Schwartz 绝对求和及同列传极限。每个 $f$ 使用原列，无需按测试重新选择子列。
* **成本依据。** 语句与选列证据约 200–500 行，小窗的统一界和极限约 500–1,300 行，四点符号、绝对求和及一般测试的延拓约 800–2,200 行。若与 Atlas 适配一同做，选列和矩的传递可共享。

[bstatement]: https://github.com/TheorySwampland/research-atlas-cache/blob/b70dac2fe7f9283ad3f8e57bc2a0a178a962e002/problem/0013-three-dimensional-ising-limit/attempt/20261211-critical-magnetic-path/paper/statement.tex
[bfield]: https://github.com/TheorySwampland/research-atlas-cache/blob/b70dac2fe7f9283ad3f8e57bc2a0a178a962e002/problem/0013-three-dimensional-ising-limit/attempt/20261211-critical-magnetic-path/paper/field.tex
[bubble]: https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output/NonGaussianQFT/Bubble.lean
[binder]: https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output/NonGaussianQFT/Binder.lean
[selcontact]: https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output/NonzeroQFT/SelectionContact.lean
[bound]: https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output/NonGaussianQFT/Lattice.lean
[pairing]: https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output/NonGaussianQFT/Current/Pairing.lean
[detection]: https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output/NonGaussianQFT/Detection.lean
[pt]: https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/d683008e423d964a39887f5196f3e331b97a923c/research/nonzero-qft/output/NonGaussianQFT/ProbeTransfer.lean
