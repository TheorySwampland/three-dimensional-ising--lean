module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The two diagonal Fourier momenta of §3.4 of the rotation audit. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open Complex Filter Set
open scoped Topology

/-- The change from spatial momentum p and complex time frequency q to the
two orthonormal diagonal coordinates. -/
def spectralDiagonalPair (p : ℝ) (q : ℂ) : ℂ × ℂ :=
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  (c * (p + q), c * (p - q))

/-- The logarithmic diamond in (A12), expressed in physical frequency coordinates. -/
def spectralFrequencyWedge : Set (ℂ × ℂ) :=
  {z | 0 < z.1.re ∧ 0 < z.2.re ∧ |z.1.arg| + |z.2.arg| < Real.pi/2}

private theorem abs_arg_eq_arctan {z : ℂ} (h : 0 < z.re) :
    |z.arg| = Real.arctan (|z.im| / z.re) := by
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
  rw [← Real.arctan_tan harg.1 harg.2, Complex.tan_arg]
  rcases le_or_gt 0 z.im with him | him
  · rw [abs_of_nonneg him, abs_of_nonneg (Real.arctan_nonneg.mpr (div_nonneg him h.le))]
  · rw [abs_of_neg him, neg_div, Real.arctan_neg,
      abs_of_neg (Real.arctan_lt_zero.mpr (div_neg_of_neg_of_pos him h))]

private theorem arctan_sum_lt_iff {a b : ℝ} (hb : 0 ≤ b) :
    Real.arctan a + Real.arctan b < Real.pi/2 ↔ a*b < 1 := by
  rcases eq_or_lt_of_le hb with h | h
  · simp [← h, Real.arctan_lt_pi_div_two]
  · rw [← lt_sub_iff_add_lt, ← Real.arctan_inv_of_pos h, Real.arctan_lt_arctan_iff,
      inv_eq_one_div, lt_div_iff₀ h]

/-- The whole open disk of radius p is the inverse image of the diagonal
wedge, including the imaginary axis between its endpoints. -/
theorem spectralDiagonalPair_mem_wedge_iff {p : ℝ} (hp : 0 < p) (q : ℂ) :
    spectralDiagonalPair p q ∈ spectralFrequencyWedge ↔ q ∈ Metric.ball 0 p := by
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  change 0 < ((c : ℂ) * (p+q)).re ∧ 0 < ((c : ℂ) * (p-q)).re ∧
    |((c : ℂ) * (p+q)).arg| + |((c : ℂ) * (p-q)).arg| < Real.pi/2 ↔ _
  simp only [Complex.re_ofReal_mul, mul_pos_iff_of_pos_left hc, Complex.arg_ofReal_mul hc,
    Complex.add_re, Complex.sub_re, Complex.ofReal_re, Metric.mem_ball, dist_zero_right]
  have hsq := Complex.sq_norm_sub_sq_re q
  have angles (hplus : 0 < p + q.re) (hminus : 0 < p - q.re) :
      |((p:ℂ)+q).arg| + |((p:ℂ)-q).arg| < Real.pi/2 ↔ q.im^2 < (p+q.re)*(p-q.re) := by
    have h₁ : 0 < ((p:ℂ)+q).re := by simpa using hplus
    have h₂ : 0 < ((p:ℂ)-q).re := by simpa using hminus
    rw [abs_arg_eq_arctan h₁, abs_arg_eq_arctan h₂]
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, zero_add, zero_sub, abs_neg,
      Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    rw [arctan_sum_lt_iff (div_nonneg (abs_nonneg _) hminus.le), div_mul_div_comm,
      div_lt_iff₀ (mul_pos hplus hminus), one_mul, ← sq, sq_abs]
  constructor
  · rintro ⟨hplus, hminus, harg⟩
    have h := (angles hplus hminus).mp harg
    nlinarith [norm_nonneg q]
  · intro h
    have h₁ := abs_le.mp (Complex.abs_re_le_norm q)
    have hpq : 0 < p + q.re := by linarith
    have hqp : 0 < p - q.re := by linarith
    refine ⟨hpq, hqp, (angles hpq hqp).mpr ?_⟩
    nlinarith [sq_lt_sq' (neg_lt_of_abs_lt (by simpa only [abs_norm] using h)) h]

/-- A holomorphic diagonal extension pulls back to a holomorphic disk function
with the two diagonal frequencies evaluated in the same chart. -/
theorem differentiableOn_spectralDiagonalPair {F : ℂ × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F spectralFrequencyWedge) {p : ℝ} (hp : 0 < p) :
    DifferentiableOn ℂ (fun q => F (spectralDiagonalPair p q)) (Metric.ball 0 p) := by
  apply hF.comp
  · unfold spectralDiagonalPair
    fun_prop
  · exact fun q hq => (spectralDiagonalPair_mem_wedge_iff hp q).2 hq

/-- Agreement on real frequencies identifies both analytic branches on their
respective half-disks. The two halves use a single continuation at imaginary frequencies. -/
theorem eqOn_halfDisk_of_realTrace {F G : ℂ → ℂ} {p : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hconv : Convex ℝ I)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 p))
    (hG : DifferentiableOn ℂ G (Complex.re ⁻¹' I))
    (trace : ∀ t : ℝ, |t| < p → t ∈ I → F t = G t) :
    EqOn F G (Metric.ball 0 p ∩ Complex.re ⁻¹' I) := by
  let U : Set ℂ := Metric.ball 0 p ∩ Complex.re ⁻¹' I
  have hopen : IsOpen U := Metric.isOpen_ball.inter (hI.preimage Complex.continuous_re)
  have hU : Convex ℝ U := (convex_ball (0 : ℂ) p).inter (hconv.linear_preimage Complex.reCLM.toLinearMap)
  intro z hz
  have hz' : ‖z‖ < p := by simpa [Metric.mem_ball] using hz.1
  have hr : (z.re : ℂ) ∈ U :=
    ⟨by simpa [Metric.mem_ball] using (Complex.abs_re_le_norm z).trans_lt hz', hz.2⟩
  have ht : Tendsto Complex.ofReal (𝓝[≠] z.re) (𝓝[≠] (z.re : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hx h => hx (Complex.ofReal_injective h))
  have hv : ∀ᶠ t : ℝ in 𝓝[≠] z.re, (t : ℂ) ∈ U := ((Complex.continuous_ofReal.tendsto z.re).mono_left nhdsWithin_le_nhds).eventually
    (hopen.mem_nhds hr)
  have he : ∀ᶠ t : ℝ in 𝓝[≠] z.re, F (t : ℂ) = G (t : ℂ) := by
    filter_upwards [hv] with t h
    exact trace t (by simpa [Metric.mem_ball] using h.1) h.2
  exact ((hF.mono inter_subset_left).analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
    ((hG.mono inter_subset_right).analyticOnNhd hopen) hU.isPreconnected hr (ht.frequently he.frequently) hz

end NonzeroQFT
end
