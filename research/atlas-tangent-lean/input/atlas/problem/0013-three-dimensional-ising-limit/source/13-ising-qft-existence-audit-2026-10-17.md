# Critical 3D Ising QFT existence and its relation to problem 13

Audit date: **2026-10-17**. The two pure-power-normalized existence statements below are subpropositions of [#13](entry.md). Both have fixed formulations and a **Supported open** verdict after this review. The later [shared-conversation follow-up](#variance-normalized-follow-up-from-the-shared-conversations) adds a different, variance-normalized statement that permits Gaussian limits and has a reported repository proof claim awaiting verification. E-QFT and E-CFT remain unnumbered. Q-V is now formally admitted as [#89](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/problems/89-ising-subsequential-qft-existence.md), a subproposition of #13 with a proof claim awaiting verification; the [admission decision](#formal-admission-of-q-v-as-89) records its independent ID and catalogue placement. #13's main statement, ratings and status are unchanged.

**Subsequent proof review, 2026-10-18.** The [independent written audit of #89](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/89-ising-qft-proof-review-2026-10-18.md) now passes the selected-tangent dependency chain and every Q-V clause, with explicit normalization and nonzero OS-vector deductions. External confirmation remains pending. References below to an unread proof chain describe the October 17 admission stage; they are not the current local-review verdict.

## Two fixed existence statements

Use exactly #13's infinite-volume free-boundary critical Gibbs measure for nearest-neighbor ferromagnetic Ising on \(\mathbb Z^3\), with unit coupling and zero magnetic field. For real Schwartz functions define

\[
\Phi_a(f)=c\,a^{3-\Delta}\sum_{x\in\mathbb Z^3}\sigma_x f(ax).
\]

**E-QFT: pure-power-normalized subsequential QFT existence.** There exist \(\Delta\in(1/2,1)\), \(c>0\), and a deterministic sequence \(a_n\downarrow0\) such that \(\Phi_{a_n}\) converges in law in \(\mathcal S'(\mathbb R^3)\) to a real random distribution \(\Phi\). For every integer \(m\ge1\) and every tuple of real Schwartz functions \(f_1,\ldots,f_m\), require convergence of the mixed moments to the corresponding finite moments of \(\Phi\). Its Schwinger functions must satisfy the full scalar Osterwalder–Schrader reconstruction hypotheses used in #13, including the regularity/growth conditions needed for reconstruction, Euclidean invariance, symmetry, reflection positivity and clustering. Finally, \(\Phi(f)\) must be non-Gaussian for at least one real Schwartz function f.

This constructs the field-generated local QFT in **2+1 Lorentzian dimensions**, by continuation from three Euclidean dimensions. It does not prove conformal invariance, independence from the cutoff subsequence, or the full operator content usually associated with the Ising CFT. Non-Gaussianity is a condition on the specified order field, not a scattering-completeness or S-matrix theorem.

**E-CFT: conformal existence.** Require E-QFT and additionally all of #13's separated-point regularity, normalized two-point function and Möbius-covariance clauses, with the same \(\Delta\). In particular \(S_2(x,y)=|x-y|^{-2\Delta}\), and all n-point functions transform with #13's scalar-primary weights wherever insertion points and their images remain finite.

The implications are

\[
\text{full #13}\ \Longrightarrow\ \text{E-CFT}\ \Longrightarrow\ \text{E-QFT}.
\]

The first implication follows by taking, for example, \(a_n=2^{-n}\) in #13's full cutoff limit. Reverse implications have not been established. In particular, E-CFT does not show that all cutoff subsequences converge to its field. E-QFT's \(\Delta\) is a normalization exponent: without dilation covariance it is not yet a proved scaling dimension or a determination of the global anomalous exponent.

These labels specify their Ising identity by lattice origin. An abstract CFT definition imposing a particular complete spectrum, a unique bootstrap solution, or exactly specified relevant operators would be a different statement, not an automatic consequence of #13. General universality across microscopic models is outside all three statements.

## Well-posedness audit

**E-QFT and E-CFT: Precision A; Pass for the specified candidate formulations.** The state, field, normalization class, sequence quantifier, topology, all-moment requirement, non-Gaussianity test and reconstruction conditions are fixed. E-CFT inherits the explicit conformal transformation domains rather than using an unspecified notion of conformality. Existence of the exponent, constants and continuum field is the conclusion, not an assumed input.

The power normalization is substantive: a result using an arbitrary scale-dependent variance normalization does not automatically supply \(c\,a^{3-\Delta}\). Reflection positivity alone does not imply every OS hypothesis; rotational invariance and clustering remain required. A proof must establish these conditions for the same limit. A counterexample must negate the existential statement, rather than merely exhibit a bad subsequence or a failed construction method.

## Open-status audit

**Verdict for both fixed candidates: Supported open, as checked on 2026-10-17.** The justification includes an unresolved non-Gaussian construction gap directly relevant to E-QFT. It is not the invalid inference that a subproblem must be open because its stronger parent is open. No complete proof, counterexample, or scope-matching resolution claim was located in the primary sources and targeted current searches.

| Source | Established content or stated gap | Relevance to these statements |
| --- | --- | --- |
| [Aizenman, 2112.04248v1, §§3 and 11](https://arxiv.org/html/2112.04248v1#S11) | Identifies non-Gaussian critical 3D scaling behavior as unproved; separates constructed ultraviolet \(\varphi^4_3\) theories from reaching criticality and identifying the Ising scaling limit | Direct evidence for an unresolved component of E-QFT, independent of conformal invariance |
| [Duminil-Copin, 2208.00864v1, §8.4](https://arxiv.org/html/2208.00864v1#S8.SS4) | Distinguishes bootstrap information from constructing the critical lattice-to-CFT limit | Supports the additional E-CFT and full-#13 gap; not used alone to certify E-QFT open |
| [Sokal, 1982, Lemma 2.2, printed p.337](https://www.numdam.org/article/AIHPA_1982__37_4_317_0.pdf) | Uniform two-point bounds give subsequential measure/moment limits with substantial OS structure; rotational invariance and clustering require further control | Compactness alone does not prove E-QFT's non-Gaussian, full-OS, prescribed-normalization conclusion |
| [Gubinelli–Hofmanová, 1810.01700v4](https://arxiv.org/abs/1810.01700v4) | Constructs non-Gaussian \(\Phi^4_3\) limit points with reflection positivity and other bounds; this argument expressly leaves rotation invariance and clustering aside | A different coefficient/tuning trajectory; it neither identifies the fixed critical Ising limit nor supplies all of E-QFT's hypotheses |
| [Rychkov–Simmons-Duffin–Zan, 1612.02436](https://arxiv.org/abs/1612.02436) | Extracts four-point non-Gaussianity from conformal-bootstrap data | Candidate-CFT evidence, not a construction of the lattice probability-law limit |
| [Yuan, 2610.21326v1, submitted October 15](https://arxiv.org/abs/2610.21326v1) | Monte Carlo and finite-size critical-behavior study | Does not claim the continuum construction required here |

The known existence of nontrivial \(\varphi^4_3\) quantum fields therefore cannot be counted as a new solution of these critical-Ising questions. Aizenman's §11 explicitly separates those achievements. Conversely, no claim is made that all three-dimensional interacting QFT existence remains open.

The review also checked 2025–2026 searches for critical Ising scaling-limit constructions, non-Gaussianity proofs and OS reconstruction. The 2026 higher-dimensional mass-scaling result [2608.24868](https://arxiv.org/abs/2608.24868) concerns d >= 4; it does not cover this d = 3 statement. AI-generated problem lists were not used as status authorities. Supported open is a bounded, source-backed literature assessment rather than proof that no unknown result exists.

## Current significance

The assessments concern an affirmative resolution beyond this dated baseline, following the [atlas criteria](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/evaluation-criteria-v2-2026-09-28.md).

| Proposition | Pure theoretical physics | Mathematics | Plausible ranges; confidence |
| --- | --- | --- | --- |
| E-QFT | **Tier 2, upper** | **Tier 1, lower** | Physics: Tier 2 upper–Tier 1 lower; mathematics: Tier 1 lower–upper; medium |
| E-CFT | **Tier 1, lower** | **Tier 1, lower** | Physics: Tier 2 upper–Tier 1 lower; mathematics: Tier 1 lower–upper; medium |
| Full #13, existing assessment | **Tier 1, lower** | **Tier 1, upper** | Existing ranges and confidence retained in its dossier |

E-QFT would give a controlled non-Gaussian continuum quantum field from the fixed critical three-dimensional model, including the reconstruction properties that compactness alone does not supply. This is a major constructive result. Its primary physics assessment is more conservative because it leaves the conformal fixed-point realization and independence from subsequence unsettled. It receives no extra credit for a complete spectrum, universality or an exact critical exponent.

E-CFT closes the conformal-existence part as well and retains most of #13's foundational physics contribution. The mathematical primary assessment remains below the complete #13 statement because a unique full cutoff limit has not been constructed. Tier assignments are qualitative, not additive: sharing a physics tier with the stronger parent does not assert equal scope, and the parent is not mechanically downgraded before a subproblem is solved.

These subproblem assessments do not change #13's present ratings. If either theorem is established, the remaining contribution of #13 should be reassessed against that new baseline. No new numbered row is admitted by this audit.

## Variance-normalized follow-up from the shared conversations

**Reviewed 2026-10-17.** The user supplied [the first shared conversation](https://chatgpt.com/s/cx_6ad2d86b96cc819185182539ddca46c6) and [its later snapshot](https://chatgpt.com/s/cx_6ad2d9ca16d881918b32cef9b2034c62). They describe the same line of discussion. Its initial formulation retained non-Gaussianity; the later QFT-existence claim explicitly permits Gaussian limits, uses variance normalization, and only constructs a subsequence. Those changes are substantive.

The precise **Q-V** formulation was initially recorded under #13 and is now maintained in [its independent #89 dossier](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/problems/89-ising-subsequential-qft-existence.md#specified-proposition). It fixes \(f_\star=e^{-|x|^2}\), \(M_a(f)=a^3\sum_x\sigma_xf(ax)\), and \(\Psi_a=M_a/\sqrt{\mathbb E M_a(f_\star)^2}\), and requires joint law/all-moment convergence, full reconstruction hypotheses and a strictly positive one-field OS norm along one common deterministic subsequence. A proof using a different fixed positive probe must justify the normalization change; the choice here is a fixed convention.

### Why this is a logical subproposition of #13

Suppose #13 holds, and denote its field by
\[
\Phi_a(f)=c\,a^{3-\Delta_\sigma}\sum_x\sigma_xf(ax).
\]
Set \(v_a=\mathbb E[\Phi_a(f_\star)^2]\). All-moment convergence gives
\[
v_a\longrightarrow v:=\mathbb E[\Phi(f_\star)^2],
\qquad 0<v<\infty.
\]
Finiteness is part of #13. Positivity follows from its positive separated two-point kernel and the nonnegative covariance measures inherited from ferromagnetism: two nonnegative, disjoint compact probes bounded by \(f_\star\) already have strictly positive cross covariance.

There is the exact identity, at each cutoff,
\[
Z_a=\frac{a^{\Delta_\sigma}}{c}\sqrt{v_a},
\qquad
\Psi_a=\frac{\Phi_a}{\sqrt{v_a}}.
\]
Consequently the **full** field-law and mixed-moment limits exist and equal those of \(\Psi=\Phi/\sqrt v\). A positive constant rescaling preserves the reconstruction conditions and non-Gaussianity. For any nonzero nonnegative \(f\in C_c^\infty(\{t>0\})\), the reflected supports are separated, so
\[
S_2^\Psi(\theta f,f)
=\frac1v\iint
  \frac{f(x)f(y)}{|\theta x-y|^{2\Delta_\sigma}}\,dx\,dy
>0.
\]
This checks nonvanishing in the OS quotient without assuming anything about contact terms on the diagonal. Thus
\[
\text{#13}\Longrightarrow
   (\text{Q-V-full and Q-V-NG}),
\qquad
\text{Q-V-full}\Longrightarrow\text{Q-V},
\qquad
\text{Q-V-NG}\Longrightarrow\text{Q-V}.
\]
E-CFT also implies Q-V-NG by the same argument along its selected subsequence. The reverse implications are not established. In particular, existence of a normalized QFT cannot by itself recover an exponent, a fixed pure-power amplitude, or special conformal covariance.

### Distinct requirements and reconstruction checks

| Formulation | Normalization | Cutoff limit | Non-Gaussianity | Conformal covariance |
| --- | --- | --- | --- | --- |
| Q-V | Fixed-probe variance | One subsequence | Permitted but not required | Not required |
| Q-V-NG | Fixed-probe variance | One subsequence | Required | Not required |
| Q-V-full | Fixed-probe variance | Full limit | Permitted but not required | Not required |
| Earlier E-QFT | \(c\,a^{3-\Delta}\), \(\Delta\in(1/2,1)\) | One subsequence | Required | Not required |
| Earlier E-CFT | Same pure power | One subsequence | Required | Required |
| Full #13 | Same pure power | Full limit | Required | Required |

Q-V-full and Q-V-NG strengthen separate axes; neither is used as a substitute for the other. In every Q-V version the reconstructed order field must survive the OS quotient. The earlier E-QFT statement explicitly demands non-Gaussianity of the random field, but does not separately state this OS-norm witness. Without a nonvanishing or contact-exclusion argument, this follow-up does not assert an additional E-QFT-to-Q-V implication.

Three checks are essential. Reflection positivity must hold for all polynomial observables, not just a two-point quadratic form. The regularity assumption must actually support a reconstruction theorem, rather than merely assert that each moment is finite or tempered. Finally, \(\mathbb E\Psi(f_\star)^2=1\) is an ordinary probability-space normalization; it does not establish a positive OS norm. For example, a covariance supported only at coincidence contributes zero to the one-field OS form for strictly positive-time probes. Q-V fixes this last issue directly by its fourth clause.

The cited [Eckmann–Epstein paper, pp. 96–99, Theorem 2 and Corollary 3](https://fiteoweb.unige.ch/~eckmannj/ps_files/Eckmann-Epstein1979_Article_Time-orderedProductsAndSchwing.pdf) expressly includes a growth hypothesis. Its role is a reconstruction theorem, not evidence that the Ising lattice limits satisfy its hypotheses; clustering and vacuum uniqueness require a separate check, supplied in the later proof review. The shared conversations' reported later estimates would discharge conditions of Q-V; they do not remove those conditions from its statement. Vacuum uniqueness within one reconstructed theory also does not prove that two cutoff subsequences have the same field law.

For Q-V-NG, non-Gaussianity is defined as in #13. A nonzero connected four-point function on separated supports is a useful stronger witness, but its equivalence to this definition for these Ising limits requires the relevant Ising-specific argument. It is not substituted into the definition on the strength of an informal claim.

### What the repository claims, and what this review establishes

At the shared conversations' pinned snapshot **bf9aed1c8cc355f13b384adebdf6e61f00820961**, the [Euclidean tangent manuscript](https://github.com/TheorySwampland/ising-model/blob/bf9aed1c8cc355f13b384adebdf6e61f00820961/research/critical-3d-ising-conformal-limit/work/euclidean-tangent-field.md) states a nonzero susceptibility-normalized subsequential field, all mixed moments, Euclidean invariance, reflection positivity for every affine plane, and polynomial clustering. It also states a nonnegative radial covariance with no contact term and positive integral over a cube. If valid, these covariance properties give both a positive variance for \(f_\star\) and a strictly positive OS witness after rescaling.

The pinned [regularity-transfer manuscript](https://github.com/TheorySwampland/ising-model/blob/bf9aed1c8cc355f13b384adebdf6e61f00820961/research/critical-3d-ising-conformal-limit-gpt-6-astra-pro-3.3.4/work/regularity-transfer.md) states all-moment transfer and a full-test-function bound of the form
\[
|S_n(F)|\le D^n\sqrt{n!}\,|F|_{sn}^{(3n)},
\]
with \(D,s\) independent of \(n\), together with references for the remaining geometric and clustering conditions. These are scope-matching ingredients for Q-V.

This review read those statements and their normalization interfaces; it did not independently verify the full dependency chain. At this formulation stage Q-V was recorded as **reported proof claim; verification pending**, with repository provenance and no independent ID. The subsequent [formal admission](#formal-admission-of-q-v-as-89) gives it #89 and the canonical status Claimed resolved; verification pending, without upgrading the proof-verification verdict. The conversations' date and commit-count calculations are not independently re-certified here.

Neither these manuscripts nor the later conversation claims to establish Q-V-NG or the unconditional Q-V-full statement. That is a conclusion about the cited proof's coverage, not a fresh comprehensive literature-status audit. The earlier Supported-open verdicts and ratings apply to E-QFT/E-CFT and are not automatically transferred to Q-V or its variants.

### The classical-normalization full limit is a different substatement

The pinned [classical field-limit manuscript](https://github.com/TheorySwampland/ising-model/blob/bf9aed1c8cc355f13b384adebdf6e61f00820961/research/critical-3d-ising-conformal-limit-3/work/classical-field-limit.md) claims
\[
X_a(f):=a^{5/2}\sum_x\sigma_xf(ax)
\Longrightarrow G_{A_c}(f),
\qquad
S_2^{G_{A_c}}(x,y)=\frac{A_c}{|x-y|},
\qquad A_c\ge0,
\]
along the full cutoff limit, with all mixed moments. Its zero-amplitude branch is the deterministic zero field. Such a conclusion does not establish Q-V-full, which uses a different normalization and requires nonvanishing after reconstruction.

There is nevertheless a direct logical relation to #13:
\[
X_a=\frac1c\,a^{\Delta_\sigma-1/2}\Phi_a
\Longrightarrow0
\]
in law and all mixed moments, since #13 requires \(\Delta_\sigma>1/2\). Therefore **classical-normalization vanishing** is itself a subproposition of #13, and the broader Gaussian-or-zero statement follows with \(A_c=0\). Under the classical-limit claim, a proof that \(A_c>0\) would instead contradict #13; that branch cannot be listed as one of its affirmative subpropositions.

For the present purpose, Q-V is the direct formulation of the conversations' QFT-existence claim. The Gaussian-or-zero result may be recorded as a separate weaker consequence, but cannot be described as having removed the subsequence restriction from the nonzero, variance-normalized QFT problem.

### Q-V significance assessment

**Assessment date: 2026-10-17.** The evaluation unit is exactly Q-V: a variance-normalized subsequential limit of the specified critical Ising state, all mixed moments, the full OS reconstruction conditions and a nonzero reconstructed field, with Gaussian limits permitted. Following the [Atlas criteria, sections 1, 4 and 5](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/evaluation-criteria-v2-2026-09-28.md), assess a correct, original, complete affirmative result. Do not include Q-V-NG, Q-V-full, an anomalous exponent, special conformal covariance, universality across models or unproved general methods.

| Domain | Primary assessment | Plausible range | Confidence |
| --- | --- | --- | --- |
| Pure theoretical physics | **Tier 2, lower** | Tier 3 upper–Tier 2 upper | Medium |
| Mathematics | **Tier 2, upper** | Tier 2 lower–Tier 1 lower | Medium |

**External knowledge baseline.** General compactness and correlation-inequality machinery already supplies important parts of the route. In particular, [Sokal, Lemma 2.2, printed p. 337](https://www.numdam.org/article/AIHPA_1982__37_4_317_0.pdf), obtains subsequential field and moment limits under a uniform two-point bound, while leaving rotation invariance and clustering unresolved in that general conclusion. This is a conditional compactness theorem, not a completed proof of Q-V for the specified critical state. Neither the existence of an abstract Gaussian QFT nor a lattice variance equal to one establishes Q-V's lattice-origin and reconstruction-nonvanishing requirements.

Constructive non-Gaussian \(\varphi^4_3\) theories are already part of the baseline. [Aizenman, section 11](https://arxiv.org/html/2112.04248v1#S11), distinguishes those ultraviolet constructions from understanding the critical three-dimensional Ising scaling regime. As a separate example of the scope distinction, [Gubinelli–Hofmanová, 1810.01700v4](https://arxiv.org/abs/1810.01700v4), constructs non-Gaussian \(\Phi^4_3\) limit points with several OS properties, but its stated conclusion leaves rotation invariance and clustering aside. Q-V is not credited as the first construction of any three-dimensional QFT or any interacting three-dimensional field.

A targeted current search for critical-3D-Ising continuum constructions and Euclidean/rotation-invariant OS limits did not locate an independent public theorem covering all of Q-V. This is a bounded source check, not an exhaustive new open-status audit; in particular, openness of the stronger non-Gaussian Ising problem is not used to infer openness of Q-V. The previously inspected repository claim remains the specific scope-matching claim awaiting verification.

**Pure theoretical physics rationale.** A successful Q-V theorem establishes that the order field of this fixed, strongly coupled critical lattice model has at least one continuum realization with the full local relativistic QFT structure and a field that does not disappear in reconstruction. Emergent continuous Euclidean symmetry and its Lorentzian reconstruction are substantive physical content. Under the Atlas criteria, controlled construction of this bridge supports Tier 2 even without a new numerical observable.

The conclusion still permits a Gaussian theory and does not select the expected interacting Ising fixed point. It supplies neither a unique cutoff limit nor a fixed scaling dimension, universal critical data or a complete operator spectrum. These limits support the lower subdivision of Tier 2. Tier 3 upper is plausible for priorities dominated by new observable information; Tier 2 upper is plausible when controlled emergence from a fixed microscopic model receives greater weight. Tier 1 is not the primary assessment because the decisive interacting-critical-theory question remains open within Q-V's own conclusion.

**Mathematical rationale.** Q-V closes a substantial existence-and-reconstruction gap for a canonical three-dimensional critical probability model. The theorem must simultaneously control a random-distribution limit, all mixed moments, continuous Euclidean symmetry, full polynomial reflection positivity, reconstruction regularity, clustering and a positive OS witness. The mathematical gain is their realization for the same actual Ising subsequence, not a reproof of the OS theorem or a list of separate axioms. This supports Tier 2 upper.

Tier 1 lower is a defensible alternative if this emergent-symmetry and QFT-existence milestone is itself treated as a foundational resolution. The primary assessment stays at Tier 2 upper because Q-V leaves the limiting theory unidentified, permits Gaussian behavior and does not settle full-limit uniqueness, an anomalous scaling exponent or the complete critical Ising construction. Tier 2 lower reflects a stronger emphasis on those remaining identification questions. No credit is assigned for a hypothetical general method beyond this fixed model.

**Comparison with the already recorded targets.**

| Specified result | Physics | Mathematics | Main additional content beyond Q-V |
| --- | --- | --- | --- |
| Q-V | Tier 2 lower | Tier 2 upper | The result assessed here |
| E-QFT, existing assessment | Tier 2 upper | Tier 1 lower | Non-Gaussian law and prescribed pure-power normalization; see the OS-nonvanishing qualification above |
| E-CFT, existing assessment | Tier 1 lower | Tier 1 lower | Non-Gaussian conformal existence with the specified exponent and two-point normalization |
| Full #13, existing assessment | Tier 1 lower | Tier 1 upper | Non-Gaussian conformal construction along the full cutoff limit |

This table compares substantive conclusions; it is not an extra implication chain or a rule that every added condition increases a tier. In particular, the earlier E-QFT statement's OS-nonvanishing qualification is retained. No significance rating is transferred from Q-V to either Q-V-NG or Q-V-full.

**Proof claim versus assessment baseline.** The pinned repository proof and its component manuscripts are the proposed Q-V achievement being evaluated, not established prior results to subtract from that same achievement. This follows the whole-result convention already used for [the CFT extensions](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/cft-expanded-result-ratings-2026-10-14.md#common-external-baseline). If Q-V were instead accepted as prior knowledge and the task were merely to verify or repackage it, that would be a different evaluation unit with no second Q-V existence increment. Pending verification alone does not require a ‡ marker: that marker denotes reliance on an unverified result used as the knowledge baseline. The present ratings do not adopt such a baseline.

This significance assessment changed neither the proof verdict nor the parent proposition. At that stage Q-V remained unnumbered and the catalogue counts were unchanged. The following admission retains these ratings and assigns the independent ID requested by the user.


## Formal admission of Q-V as #89

**Admitted 2026-10-17 at the user's request.** The unchanged Q-V proposition is now [#89, Variance-normalized nonzero QFT from critical 3D Ising](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/problems/89-ising-subsequential-qft-existence.md). Its parent is [#13](entry.md), with the proved logical implication #13 ⇒ #89. The parent keeps its own proposition, Supported open status and ratings.

| Admission field | Recorded value |
| --- | --- |
| Stable ID and parent | #89; subproposition of #13 |
| Precision | A |
| Well-posedness | Pass for the specified candidate formulation |
| Pure theoretical physics | Tier 2, lower |
| Mathematics | Tier 2, upper |
| Proof status | Claimed resolved; verification pending |
| Canonical placement | Verification-pending register; parent relationship retained |

**Formulation audit.** The fixed free critical Gibbs state, Gaussian probe, state-defined variance normalization, one common deterministic cutoff sequence, all Schwartz mixed moments, inherited full OS reconstruction convention and strictly positive OS-norm witness make the completion criterion explicit. Gaussian limits are permitted. The non-Gaussian and full-cutoff strengthenings are not silently included. This passes the Atlas A-grade standard for the specified candidate; no proof-correctness conclusion follows from the grade.

**Claim-scope audit.** The inspected Euclidean-tangent and regularity-transfer manuscripts at snapshot **bf9aed1c8cc355f13b384adebdf6e61f00820961**, together with the explicit fixed-probe normalization and nonvanishing interface, claim the full registered Q-V scope. The dossier pins these sources and lists the remaining verification tasks. Admission standardizes the earlier reported-claim wording to the Atlas status **Claimed resolved; verification pending**. The status records a matching candidate proof chain, not independent verification, a new proof audit or certification of the shared conversations' historical commit counts.

**Ratings.** Retain physics Tier 2 lower and mathematics Tier 2 upper, with the ranges and medium confidence stated above. The candidate proof is the achievement under assessment, not an accepted conditional knowledge baseline, so no ‡ marker is added. No ratings or proof claims are transferred to E-QFT, E-CFT, Q-V-NG, Q-V-full or full #13.

**Placement and counts at admission.** #89 has its canonical row in the [verification-pending register](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/announced-resolutions.md#problem-89), and is linked under #13 and from the [subproblem navigation](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/subproblems.md#subproblems-awaiting-verification). It is not duplicated in the active subproblem table. The October 17 admission left **79 ranked main targets, two active numbered subproblems and eight pending claims: 89 stable IDs, including 81 active propositions**. The eight pending entries all have precision A. If the Q-V claim fails, the same #89 dossier returns to the active subproblem register under #13 after a status reassessment.

The index, QFT-foundations topic navigation, parent dossier, main-table navigation, pending evidence table and root overview are synchronized. The integrity checker now validates parent metadata for pending subproblems while preserving mutually exclusive catalogue counts. Earlier dated totals in this record and other admission records remain historical.
