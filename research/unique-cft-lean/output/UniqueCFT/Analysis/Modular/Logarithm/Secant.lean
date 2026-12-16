module

public import UniqueCFT.Analysis.Modular.Logarithm.Exponential
public import UniqueCFT.Analysis.Modular.Logarithm.Converse
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Right secants of the real Laplace transform. Their lower bound is
an integrable secant at a fixed positive time. This handles both a
finite derivative and the converse implication from a bounded family
of secants to a finite logarithmic form. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Logarithm

open Filter MeasureTheory Set
open scoped Topology Real InnerProductSpace

def quotient (t a : ℝ) : ℝ := (1 - Real.exp (-t * a)) / t

theorem quotient_tendsto (a : ℝ) :
    Tendsto (fun t => quotient t a) (𝓝[>] 0) (𝓝 a) := by
  have hd : HasDerivAt (fun t => 1 - Real.exp (-t * a)) a 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).neg.mul_const a).exp.const_sub 1)
  simpa only [quotient, zero_add, neg_zero, zero_mul, Real.exp_zero, sub_self,
    sub_zero, smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right

theorem quotient_le {t : ℝ} (ht : 0 < t) (a : ℝ) : quotient t a ≤ a := by
  rw [quotient,div_le_iff₀ ht]
  linarith [Real.add_one_le_exp (-t * a)]

theorem quotient_anti {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) (a : ℝ) :
    quotient u a ≤ quotient t a := by
  have hu := ht.trans_le htu
  have hh := convexOn_exp.2 (mem_univ (-u*a)) (mem_univ 0)
    (div_nonneg ht.le hu.le) (sub_nonneg.mpr ((div_le_one hu).mpr htu))
    (by ring : t/u + (1-t/u) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hh
  rw [show t/u * (-u*a) = -t*a by field_simp] at hh
  unfold quotient
  rw [div_le_div_iff₀ hu ht]
  have he := mul_le_mul_of_nonneg_left hh hu.le
  field_simp at he
  simp only [neg_mul]
  linarith only [he]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : StandardSubspace E} {x y : E}

def laplace (S : StandardSubspace E) (x : E) (t : ℝ) :=
  ∫ s, quotient t (angular s.val) ∂spectral S x

theorem integrable_quotient (h : Graph S x y) {t : ℝ} (ht : 0 ≤ t) (hp : t ≤ 2 * π) :
    Integrable (fun s => quotient t (angular s.val)) (spectral S x) :=
  ((integrable_const _).sub (exponential_integrable h ht hp)).div_const _

theorem laplace_eq (h : Graph S x y) {t : ℝ} (ht : 0 ≤ t) (hp : t ≤ 2 * π) :
    laplace S x t =
      (‖x‖ ^ 2 - ∫ s, Real.exp (-t * angular s.val) ∂spectral S x) / t := by
  unfold laplace quotient
  rw [integral_div, integral_sub (integrable_const _) (exponential_integrable h ht hp),
    integral_const, smul_eq_mul, mul_one, spectral_mass]

private theorem edge_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 2 * π := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (show 0 < 2 * π by positivity))] with t ht hu
  exact ⟨ht,le_of_lt hu⟩

private theorem quotient_abs {t : ℝ} (ht : 0 < t) (hp : t ≤ 2*π) (a : ℝ) :
    ‖quotient t a‖ ≤ ‖a‖ + ‖quotient (2*π) a‖ := by
  simp only [Real.norm_eq_abs]
  rw [abs_le]
  constructor
  · have hl := quotient_anti ht hp a
    have hn := neg_le_abs (quotient (2*π) a)
    linarith only [abs_nonneg a, hn, hl]
  · exact le_trans (quotient_le ht _) (le_add_of_le_of_nonneg (le_abs_self _) (abs_nonneg _))

theorem laplace_tendsto (h : Graph S x y) (hi : IntegrableOn (gap S x) (Ioi 0)) :
    Tendsto (laplace S x) (𝓝[>] 0) (𝓝 (entropy S x / (2 * π))) := by
  obtain ⟨hi',he⟩ := entropy_integral S x hi
  have ha : Integrable (fun s => angular s.val) (spectral S x) := hi'.div_const _
  have hd := integrable_quotient h (t := 2*π) (by positivity) le_rfl
  rw [he, ← integral_div]
  change Tendsto (fun t => ∫ s, quotient t (angular s.val) ∂spectral S x) _
    (𝓝 (∫ s, angular s.val ∂spectral S x))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => ‖angular s.val‖ + ‖quotient (2*π) (angular s.val)‖) ?_ ?_
    (ha.norm.add hd.norm) (ae_of_all _ fun s => quotient_tendsto (angular s.val))
  · filter_upwards [edge_mem] with t ht
    exact (integrable_quotient h ht.1.le ht.2).aestronglyMeasurable
  · filter_upwards [edge_mem] with t ht
    exact ae_of_all _ fun s => quotient_abs ht.1 ht.2 (angular s.val)

/-- No prior logarithmic integrability is needed when the one-sided
Laplace slopes have a bounded subsequence. -/
theorem integrable_gap_of_laplace (h : Graph S x y) {C : ℝ}
    (hb : ∃ᶠ t in 𝓝[>] 0, laplace S x t ≤ C) : IntegrableOn (gap S x) (Ioi 0) := by
  let f (t : ℝ) (s : spectrum ℝ (transform S)) :=
    quotient (max 0 (min t (2 * π))) (angular s.val)
  have hi (t : ℝ) : Integrable (f t) (spectral S x) :=
    integrable_quotient h (le_max_left _ _) (max_le (by positivity) (min_le_right _ _))
  have hd := integrable_quotient h (t := 2*π) (by positivity) le_rfl
  apply integrable_gap_of_angular S x
  refine integrable_of_frequent_bound (l := 𝓝[>] 0)
    (C := C + ∫ s, 2 * ‖quotient (2 * π) (angular s.val)‖ ∂spectral S x) hi
    (by apply Measurable.aestronglyMeasurable; unfold angular logRatio; fun_prop) ?_ ?_
  · refine ae_of_all _ fun s => (quotient_tendsto _).congr' ?_
    filter_upwards [edge_mem] with t ht
    simp only [f, min_eq_left ht.2, max_eq_right ht.1.le]
  · refine (hb.and_eventually edge_mem).mono ?_
    rintro t ⟨ht,ha⟩
    have hf : f t = fun s => quotient t (angular s.val) := by
      funext s
      simp only [f, min_eq_left ha.2, max_eq_right ha.1.le]
    have hi' := integrable_quotient h ha.1.le ha.2
    rw [hf]
    refine le_trans ?_ (add_le_add_left ht _)
    rw [laplace, ← integral_add hi' (hd.norm.const_mul 2)]
    refine integral_mono hi'.norm (hi'.add (hd.norm.const_mul 2)) ?_
    intro s
    simp only [Real.norm_eq_abs]
    rw [abs_le]
    constructor
    · linarith [quotient_anti ha.1 ha.2 (angular s.val),
        neg_le_abs (quotient (2*π) (angular s.val))]
    · exact le_add_of_nonneg_right (mul_nonneg zero_le_two (abs_nonneg _))

end UniqueCFT.Modular.Logarithm
end
