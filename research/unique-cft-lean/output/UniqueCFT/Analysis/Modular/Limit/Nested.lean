module

public import UniqueCFT.Analysis.Modular.Limit.Truncate
public import UniqueCFT.Analysis.Modular.Limit.Separation
public import UniqueCFT.Analysis.Modular.Limit.Decreasing
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.Linarith

/-! Nested limits without a prior separation hypothesis. The limiting
compression cannot have the eigenvalue one when the modular derivatives
are eventually bounded on a dense set. Once separation is proved, strong
convergence passes the graph identities to the modular group at the
limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex ClosedSubmodule Filter
open scoped Topology InnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {N : ι → VonNeumannAlgebra E} {Ω : E} {l : Filter ι}

theorem nested_compression (hc : CoreFor (eventual N l) M) (hn : ∀ᶠ i in l, N i ≤ M) (Ω : E) :
    StrongOp (fun i => compression (localSpace (N i) Ω)) l (compression (localSpace M Ω)) := by
  have h := eventual_inner hc Ω
  have h' : (localSpace M Ω).symplComp ≤
      innerLimit (fun i => (localSpace (N i) Ω).symplComp) l := by
    intro x hx
    apply innerLimit_of_eventually
    filter_upwards [hn] with i hi
    exact mem_symplComp_iff.mpr fun y hy =>
      mem_symplComp_iff.mp hx _ (localSpace_mono hi Ω hy)
  intro x
  have h₁ := proj_limit h h' x
  have h₂ := (proj_limit h h' (I • x)).const_smul (-I)
  simp only [proj_I, ← mul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at h₂
  exact (h₁.add h₂).const_smul (1/2 : ℝ)

private theorem orthogonal_fixed {K : ClosedSubmodule ℝ E} {x y : E}
    (hy : compression K y = y) {b : ℝ}
    (hb : ∀ n, ‖cfc (frequency n) (compression K) x‖ ≤ b) : ⟪y,x⟫_ℂ = 0 := by
  have hr : compression K y = (1:ℝ) • y := by rw [one_smul, hy]
  have hh (n : ℕ) : level n * ‖⟪y,x⟫_ℂ‖ ≤ ‖y‖ * b := by
    let A := cfc (frequency n) (compression K)
    have ha : IsSelfAdjoint A := (cfc_star _ _).symm
    have hs := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ha).apply_clm y x
    have he : A y = level n • y := by
      unfold A
      rw [cfc_eigen (compression_selfAdjoint K) hr (frequency_continuous _),
        frequency_at_one]
    have hm := (norm_inner_le_norm (𝕜 := ℂ) y (A x)).trans
      (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))
    rwa [← hs, he, ← Complex.coe_smul, inner_smul_left, conj_ofReal, norm_mul, norm_real,
      Real.norm_eq_abs, abs_of_pos (level_pos _)] at hm
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  have ht : Tendsto level atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 16)
  obtain ⟨n,hN⟩ := (ht.eventually (eventually_gt_atTop (‖y‖ * b / ‖⟪y,x⟫_ℂ‖))).exists
  exact ((div_lt_iff₀ hp).mp hN).not_ge (hh n)

variable [l.NeBot]

/-- Eventual derivative bounds on a dense set imply that the limiting
vacuum is separating. The approximating family need only approach from
inside and contain a common core eventually. -/
theorem nested_cyclic_dual (h : Cyclic M Ω)
    (k : ∀ i, Cyclic (N i) Ω) (k' : ∀ i, Cyclic (N i).commutant Ω)
    (hc : CoreFor (eventual N l) M) (hn : ∀ᶠ i in l, N i ≤ M)
    {D : Set E} (hd : Dense D)
    (hg : ∀ x ∈ D, ∃ (y : ι → E) (b : ℝ), ∀ᶠ i in l,
      HasDerivAt (fun t => motion (standard (k i) (k' i)) t x) (y i) 0 ∧ ‖y i‖ ≤ b) :
    Cyclic M.commutant Ω := by
  refine cyclic_dual_of_separating h (separating_of_no_fixed fun z hz => ?_)
  have he : ∀ x ∈ D, ⟪z,x⟫_ℂ = 0 := by
    intro x hx
    obtain ⟨y,b,hb⟩ := hg x hx
    apply orthogonal_fixed hz (b := b)
    intro n
    have ht := (nested_compression hc hn Ω).cfc_compression (frequency_continuous n) x
    refine le_of_tendsto ht.norm ?_
    filter_upwards [hb] with i hi
    exact (generator_norm_le_derivative hi.1 n).trans hi.2
  have hz' : IsClosed {x : E | ⟪z,x⟫_ℂ = 0} := isClosed_eq (by fun_prop) continuous_const
  have hh : ⟪z,z⟫_ℂ = 0 := closure_minimal (fun {_} hx => he _ hx) hz' (hd z)
  exact inner_self_eq_zero.mp hh

private theorem orbit_derivative_at {S : StandardSubspace E} {x y : E}
    (h : HasDerivAt (fun t => motion S t x) y 0) (s : ℝ) :
    HasDerivAt (fun t => motion S t x) (motion S s y) s := by
  have he := ((motion S s).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [motion_add S s, Function.comp_apply, zero_add, motion_zero] using! he.tendsto_slope_zero

private theorem orbit_closed {S : StandardSubspace E} {x y : ℕ → E} {ξ η : E}
    (hx : Tendsto x atTop (𝓝 ξ)) (hy : Tendsto y atTop (𝓝 η))
    (hd : ∀ n, HasDerivAt (fun t => motion S t (x n)) (y n) 0) :
    HasDerivAt (fun t => motion S t ξ) η 0 := by
  have ht : TendstoUniformly (fun n t => motion S t (y n)) (fun t => motion S t η) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hy ε hε] with n hn
    intro t
    rw [(motion S t).isometry.dist_eq, dist_comm]
    exact hn
  have he := hasDerivAt_of_tendstoUniformly (f := fun n t => motion S t (x n))
    (g := fun t => motion S t ξ) ht (Eventually.of_forall fun n => orbit_derivative_at (hd n))
    (fun t => ((motion S t).continuous.tendsto ξ).comp hx) 0
  rwa [motion_zero] at he

/-- Strong convergence of the derivatives implies the derivative
identity at the limiting algebra. -/
theorem nested_derivative (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (k : ∀ i, Cyclic (N i) Ω) (k' : ∀ i, Cyclic (N i).commutant Ω)
    (hc : CoreFor (eventual N l) M) (hn : ∀ᶠ i in l, N i ≤ M)
    {x v : E} {y : ι → E} (hy : Tendsto y l (𝓝 v))
    (hv : ∀ᶠ i in l, HasDerivAt (fun t => motion (standard (k i) (k' i)) t x) (y i) 0) :
    HasDerivAt (fun t => motion (standard h h') t x) v 0 := by
  let S := standard h h'
  have ht : StrongOp (fun i => transform (standard (k i) (k' i))) l (transform S) :=
    nested_compression hc hn Ω
  refine orbit_closed (S := S) (low_tendsto S x) (low_tendsto S v) (fun n => ?_)
  have hh : low S n v = I • generator S n (low S n x) := by
    have h₀ := ht.cfc_transform (middle_continuous n)
    have h₁ := ht.cfc_transform (frequency_continuous n)
    have hm (i) : ‖low (standard (k i) (k' i)) n‖ ≤ 1 :=
      norm_cfc_le zero_le_one fun s _ => by
        rw [Real.norm_eq_abs,abs_of_nonneg (middle_mem n s).1]
        exact (middle_mem n s).2
    exact tendsto_nhds_unique ((h₀.apply hm hy).congr' (hv.mono fun _ hi => derivative_low hi n))
      ((h₁.apply (fun i => generator_bound (standard (k i) (k' i)) n) (h₀ x)).const_smul I)
  rw [hh]
  simp_rw [motion_low]
  exact approx_derivative _ _ _

end UniqueCFT.Modular
end
