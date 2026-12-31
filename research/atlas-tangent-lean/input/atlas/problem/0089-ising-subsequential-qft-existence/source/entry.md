# 89. Variance-normalized nonzero QFT from critical 3D Ising

[Parent #13](13-three-dimensional-ising-limit.md) · [Main comparison entry](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/hep-th-open-problems-significance-2026-09-28.md#problem-89) · [Verification-pending register](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/announced-resolutions.md#problem-89) · [Formulation, significance and admission record](13-ising-qft-existence-audit-2026-10-17.md#formal-admission-of-q-v-as-89) · [Independent written proof review](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/89-ising-qft-proof-review-2026-10-18.md)

Stable problem ID: 89. Formulated, assessed and admitted 2026-10-17. **Well-posedness: Pass for the specified candidate formulation. Precision: A. Open status: Claimed resolved; verification pending.**

**Proof review, 2026-10-18: local independent written review passed.** All Q-V clauses are covered by the inspected chain and the explicit normalization/nonzero-OS deduction. External confirmation remains pending; this is a single-assistant written audit, not a formal certificate or peer review.

**Parent problem: [#13](13-three-dimensional-ising-limit.md).**

Q-V retains its name as the variance-normalized QFT-existence subproposition of #13. Its canonical catalogue placement is the verification-pending register, with the parent relationship retained. It is not counted again as an active subproblem or a ranked main-table target.

## Specified proposition

Let \(\mu_{\beta_c}^{\mathrm f}\) be the infinite-volume limit of free-boundary box measures for the ferromagnetic nearest-neighbor Ising model on \(\mathbb Z^3\), with spins \(\sigma_x\in\{-1,1\}\), unit coupling, zero magnetic field and critical inverse temperature \(\beta_c\). All expectations below use this same state.

Fix \(f_\star(x)=e^{-|x|^2}\). For every \(a>0\) and real Schwartz function \(f\), define
\[
M_a(f)=a^3\sum_{x\in\mathbb Z^3}\sigma_x f(ax),
\qquad
Z_a=\bigl(\mathbb E[M_a(f_\star)^2]\bigr)^{1/2},
\qquad
\Psi_a(f)=Z_a^{-1}M_a(f).
\]
The lattice sums converge absolutely. Moreover \(0<Z_a<\infty\): the positive diagonal contribution and nonnegative ferromagnetic two-point correlations give strict positivity. This fixes the normalization at every cutoff without an adjustable exponent or amplitude.

Prove that there exists one deterministic sequence \(a_j\downarrow0\) such that:

1. \(\Psi_{a_j}\) converges in law in \(\mathcal S'(\mathbb R^3)\) to a real random distribution \(\Psi\).
2. For every integer \(n\ge1\) and all real Schwartz functions \(f_1,\ldots,f_n\), the mixed moments converge along that same sequence to the corresponding finite moments of \(\Psi\). In particular, \(\mathbb E\Psi(f_\star)^2=1\), and spin-flip symmetry gives zero mean.
3. The full Schwinger hierarchy satisfies the scalar Osterwalder–Schrader reconstruction hypotheses used in #13: the regularity and growth conditions required for reconstruction, full Euclidean invariance, permutation symmetry, polynomial reflection positivity and clustering. The resulting scalar Wightman theory in \(2+1\) Lorentzian dimensions has a positive Hilbert space, Poincaré covariance, the forward-cone spectrum condition, locality and a unique cyclic vacuum.
4. The reconstructed field is nonzero. Explicitly, with \(\theta(t,\mathbf x)=(-t,\mathbf x)\) and \(\theta f=f\circ\theta\), require a real \(f\in C_c^\infty(\{t>0\})\) such that
   \[
   S_2(\theta f,f)=\mathbb E[\Psi(\theta f)\Psi(f)]>0.
   \]
   Centering makes this OS vector orthogonal to the vacuum; its strictly positive norm prevents the field from disappearing in the reconstruction quotient.

Gaussian limits are permitted. The statement does not require pure-power normalization, non-Gaussianity, conformal covariance, a specified scaling dimension or convergence along the full cutoff limit. Ordinary variance equal to one cannot replace clause 4.

**Precision A.** The lattice state, fixed probe, normalization, sequence quantifier, test-function class, law and moment convergence, reconstruction convention and nonvanishing criterion are fixed. The standard OS hypotheses are inherited from #13; merely having finite moments or two-point reflection positivity does not meet them. No uniqueness of the selected subsequence or of different continuum-limit laws is asserted. The [formulation audit](13-ising-qft-existence-audit-2026-10-17.md#formal-admission-of-q-v-as-89) passes this exact candidate.

**Scope: candidate formalization / QFT-existence subproblem of #13.** The Ising identity is specified by the lattice origin. The assertion concerns the order-field-generated theory, and does not identify the full interacting Ising CFT.

## Relation to #13 and nearby variants

Full #13 implies #89. If \(\Phi_a\) is the field of #13 and \(v_a=\mathbb E[\Phi_a(f_\star)^2]\), its all-moment convergence and positive separated two-point kernel give \(v_a\to v\in(0,\infty)\). Exactly at each cutoff,
\[
\Psi_a=\frac{\Phi_a}{\sqrt{v_a}}
\Longrightarrow\frac{\Phi}{\sqrt v}.
\]
This yields the full limit and preserves the OS properties. For any nonzero nonnegative \(f\in C_c^\infty(\{t>0\})\),
\[
S_2^\Psi(\theta f,f)
=\frac1v\iint\frac{f(x)f(y)}
 {|\theta x-y|^{2\Delta_\sigma}}\,dx\,dy>0.
\]
The reflected supports are separated, so diagonal contact terms cannot affect this witness. The [detailed deduction](13-ising-qft-existence-audit-2026-10-17.md#why-this-is-a-logical-subproposition-of-13) also explains positivity of \(v\).

The unnumbered variants **Q-V-NG** and **Q-V-full** respectively add non-Gaussianity and full-cutoff convergence. #13 implies both; each implies #89, but neither implication between those two variants is asserted. Neither variant inherits #89's proof claim. The earlier E-QFT retains pure-power normalization and non-Gaussianity, and is a different formulation.

The classical-normalization Gaussian-or-zero limit discussed in the source does not prove Q-V-full: its zero branch cannot supply the nonzero field required here.

## Proof claim and verification status

**Catalogue verdict: Claimed resolved; verification pending. Local proof-review verdict: pass, 2026-10-18.** The reviewed repository snapshot is **bf9aed1c8cc355f13b384adebdf6e61f00820961** of TheorySwampland/ising-model. The shared conversations supplied provenance, and the October 17 review established the claim's scope. The [October 18 independent written audit](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/89-ising-qft-proof-review-2026-10-18.md) now checks the selected-tangent dependency chain rather than only the theorem statements. It finds no blocking gap for the unchanged Q-V proposition. The source's reported internal reviews are not used as evidence of correctness.

| Pinned source | Ingredient for this target | Completed local review |
| --- | --- | --- |
| [Euclidean tangent manuscript](https://github.com/TheorySwampland/ising-model/blob/bf9aed1c8cc355f13b384adebdf6e61f00820961/research/critical-3d-ising-conformal-limit/work/euclidean-tangent-field.md) | Susceptibility-normalized subsequential field, all mixed moments, Euclidean invariance, polynomial RP, clustering and contact-free covariance | Pass: the selector, full covariance, polynomial spectral cones, separated analyticity and all-order rotations were checked in both exhaustive susceptibility-growth branches |
| [Regularity-transfer manuscript, sections 5–6](https://github.com/TheorySwampland/ising-model/blob/bf9aed1c8cc355f13b384adebdf6e61f00820961/research/critical-3d-ising-conformal-limit-gpt-6-astra-pro-3.3.4/work/regularity-transfer.md) | Moment transfer and a full-test-function bound \(\lvert S_n(F)\rvert\le D^n\sqrt{n!}\,\lVert F\rVert_{sn}\), with \(D,s\) independent of \(n\) | Pass: common seminorms and growth are matched to scalar reconstruction; full polynomial RP, clustering and vacuum uniqueness hold on this same limit |
| [Exact normalization and nonzero OS vector](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/89-ising-qft-proof-review-2026-10-18.md#4-exact-normalization-and-an-explicit-nonzero-os-vector) | The registered fixed-probe normalization and a one-field vector surviving the OS null quotient | Pass: \(v_j\to v>0\), the exact identity \(\Psi_{a_j}=Y_j/\sqrt{v_j}\), and an explicit positive-time test with strictly positive reflected norm |

The audit explicitly supplies the two final deductions from the source normalization to Q-V. They add no physical hypothesis. The remaining task is external reproduction of the written chain, especially the finite-mirror continuation and all-order rotation argument; no formalization or community acceptance is recorded. Canonical pending placement is retained with this completed local review clearly distinguished from external confirmation. No proof status is transferred to the non-Gaussian, full-cutoff or conformal targets. If a gap invalidates coverage of Q-V, reassess its status and move the same stable ID to the active subproblem register under #13.

## Current significance

**Knowledge baseline, 2026-10-17.** The assessment concerns the complete Q-V result relative to external prior knowledge. General compactness already supplies substantial subsequential field and moment control; [Sokal, Lemma 2.2](https://www.numdam.org/article/AIHPA_1982__37_4_317_0.pdf), leaves rotation invariance and clustering outside that general conclusion. Existing three-dimensional \(\varphi^4\) constructions do not by themselves identify this exact critical Ising limit. The pinned candidate proof is the achievement being assessed, not prior accepted knowledge to subtract from itself.

**Pure theoretical physics: Tier 2, lower.** Constructs at least one nonzero local relativistic QFT directly from the specified critical cubic-lattice model, including emergent continuous symmetry and controlled reconstruction. The conclusion still allows a Gaussian theory and supplies neither the interacting Ising fixed point nor unique critical data. This supports a substantial construction result without the full #13 contribution.

**Mathematics: Tier 2, upper.** Establishes the simultaneous random-field, all-moment, Euclidean-symmetry, reflection-positivity, regularity, clustering and reconstruction-nonvanishing properties for the same Ising subsequence. This closes a substantial existence-and-reconstruction gap. Non-Gaussianity, full-limit uniqueness and identification of the limiting critical theory remain outside the statement.

**Plausible ranges and confidence.** Physics: Tier 3 upper–Tier 2 upper, medium. Mathematics: Tier 2 lower–Tier 1 lower, medium. The [detailed significance assessment](13-ising-qft-existence-audit-2026-10-17.md#q-v-significance-assessment) explains the sensitivity to priorities. Rating confidence is separate from confidence in the proof claim; pending verification alone does not introduce a ‡ baseline marker.

**Cross-field contribution.** Provides a rigorous passage from the fixed critical statistical model to a nonzero field-generated relativistic QFT.

**Limits.** No universal model class, non-Gaussianity, conformal structure, exact exponent, full cutoff limit, full operator spectrum or unknown general proof method is credited. Parent #13 retains its own statement, Supported open status and independent ratings.
