module

public import UniqueCFT.Analysis.HankelDifference
public import UniqueCFT.Analysis.HankelOrder
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp

/-! In three Euclidean dimensions, transverse integration of a reflected
time difference makes the negative derivative of t K(t) Hankel positive.
The equality case is exactly the Coulomb kernel up to field units. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Set MeasureTheory
open scoped Topology

variable {f K : ℝ → ℝ} {t b : ℝ}

/-- Two mean-value theorems express a difference of adjacent integrals as a
point derivative, at a point between their outer endpoints. -/
theorem adjacentDifference_mean_value (hf : DifferentiableOn ℝ f (Ioi 0))
    (ht : 0 < t) (hb : 0 < b) :
    ∃ x ∈ Ioo t (t+b+b), adjacentDifference f b t / b^2 = -deriv f x := by
  let g : ℝ → ℝ := fun x => f x - f (x + b)
  let G : ℝ → ℝ := fun x => ∫ u in t..x, g u
  have hc := hf.continuousOn
  have hshift : ContinuousOn (fun x => f (x + b)) (Ioi 0) :=
    hc.comp (continuous_id.add continuous_const).continuousOn fun _ hx => add_pos hx hb
  have hgc : ContinuousOn g (Ioi 0) := hc.sub hshift
  have hG (x) (hx : x ∈ Icc t (t+b)) : HasDerivAt G (g x) x := by
    have hx' : x ∈ Ioi (0:ℝ) := ht.trans_le hx.1
    exact intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc hx.1 (hgc.mono fun _ hu => ht.trans_le hu.1))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hgc x hx')
      (hgc.continuousAt (isOpen_Ioi.mem_nhds hx'))
  have hgb : G (t+b) = adjacentDifference f b t := by
    have hle := (lt_add_of_pos_right t hb).le
    have hsub : Icc t (t+b) ⊆ Ioi 0 := fun _ hx => ht.trans_le hx.1
    unfold G g adjacentDifference
    rw [intervalIntegral.integral_sub
      ((hc.mono hsub).intervalIntegrable_of_Icc hle)
      ((hshift.mono hsub).intervalIntegrable_of_Icc hle),
      intervalIntegral.integral_comp_add_right]
  obtain ⟨u, hu, heu⟩ := exists_hasDerivAt_eq_slope G g (lt_add_of_pos_right t hb)
    (fun x hx => (hG x hx).continuousAt.continuousWithinAt)
    (fun x hx => hG x (Ioo_subset_Icc_self hx))
  have hGt : G t = 0 := intervalIntegral.integral_same
  rw [hgb, hGt, sub_zero, add_sub_cancel_left] at heu
  obtain ⟨x, hx, hex⟩ := exists_deriv_eq_slope f (lt_add_of_pos_right u hb)
    (hc.mono fun _ h => (ht.trans hu.1).trans_le h.1)
    (hf.mono fun _ h => (ht.trans hu.1).trans h.1)
  refine ⟨x, ⟨hu.1.trans hx.1, hx.2.trans (by linarith [hu.2])⟩, ?_⟩
  rw [hex, add_sub_cancel_left, ← neg_div, neg_sub]
  change _ = g u / b
  rw [heu, sq, div_mul_eq_div_div]

/-- The normalized adjacent difference approaches the negative derivative
on the positive axis. No derivative bounds at zero or infinity are needed. -/
theorem adjacentDifference_tendsto (hf : ContDiffOn ℝ 1 f (Ioi 0)) (ht : 0 < t) :
    Tendsto (fun b => adjacentDifference f b t / b^2) (𝓝[>] 0) (𝓝 (-deriv f t)) := by
  have hd : ContinuousAt (deriv f) t :=
    (hf.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).continuousAt (isOpen_Ioi.mem_nhds ht)
  have he (b : ℝ) : ∃ x : ℝ, 0 < b →
      x ∈ Ioo t (t+b+b) ∧ adjacentDifference f b t / b^2 = -deriv f x := by
    by_cases hb : 0 < b
    · obtain ⟨x, hx, h⟩ := adjacentDifference_mean_value (hf.differentiableOn one_ne_zero) ht hb
      exact ⟨x, fun _ => ⟨hx, h⟩⟩
    · exact ⟨t, fun h => (hb h).elim⟩
  choose x hx using he
  have hb : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  have hi : Tendsto (fun b : ℝ => t+b+b) (𝓝[>] 0) (𝓝 t) := by
    have hid : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((tendsto_const_nhds (x := t)).add hid).add hid
  have hlim : Tendsto x (𝓝[>] 0) (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
      (hb.mono fun b h => (hx b h).1.1.le) (hb.mono fun b h => (hx b h).1.2.le)
  exact (hd.tendsto.comp hlim).neg.congr' (hb.mono fun b h => (hx b h).2.symm)

/-- The radial derivative Hankel inequality from reflection positivity alone. -/
theorem RadialRP.hankel_derivative (h : RadialRP K)
    (hc : ContDiffOn ℝ 1 K (Ioi 0)) (hm : AntitoneOn K (Ioi 0)) (hz : Tendsto K atTop (𝓝 0)) :
    HankelPositive (fun t => -deriv (fun x => x * K x) t) := by
  let f := fun x => x * K x
  have hf : ContDiffOn ℝ 1 f (Ioi 0) := contDiffOn_id.mul hc
  intro n t a ht
  have hlim : Tendsto (fun b : ℝ => ∑ i, ∑ j,
      a i * a j * (adjacentDifference f b (t i + t j) / b^2)) (𝓝[>] 0)
      (𝓝 (∑ i, ∑ j, a i * a j * -deriv f (t i + t j))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (adjacentDifference_tendsto hf (add_pos (ht i) (ht j))).const_mul _
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hpos := h.adjacent_difference_positive hc.continuousOn hm hz hb n t a ht
  simpa only [Finset.sum_div, mul_div_assoc, f] using div_nonneg hpos (sq_nonneg b)

/-- Strict monotonicity of the radial moment, except in the Coulomb case. -/
theorem RadialRP.strictAntiOn_or_coulomb (h : RadialRP K)
    (hc : ContDiffOn ℝ 1 K (Ioi 0)) (hm : AntitoneOn K (Ioi 0)) (hz : Tendsto K atTop (𝓝 0)) :
    StrictAntiOn (fun t => t * K t) (Ioi 0) ∨ (∃ C : ℝ, ∀ t : ℝ, 0 < t → K t = C / t) := by
  have hf : DifferentiableOn ℝ (fun x => x * K x) (Ioi 0) :=
    differentiableOn_id.mul (hc.differentiableOn one_ne_zero)
  rcases strictAntiOn_or_constant_of_hankel hf (h.hankel_derivative hc hm hz) with hs | ⟨C, hC⟩
  · exact Or.inl hs
  · exact Or.inr ⟨C, fun t ht => (eq_div_iff ht.ne').mpr ((mul_comm _ _).trans (hC t ht))⟩

/-- The radial comparison is strict at every scale except when the kernel is Coulomb. -/
theorem RadialRP.strict_or_coulomb (h : RadialRP K)
    (hc : ContDiffOn ℝ 1 K (Ioi 0)) (hm : AntitoneOn K (Ioi 0)) (hz : Tendsto K atTop (𝓝 0)) :
    (∀ t : ℝ, 0 < t → 2 * K (2 * t) < K t) ∨ (∃ C : ℝ, ∀ t : ℝ, 0 < t → K t = C / t) := by
  refine (h.strictAntiOn_or_coulomb hc hm hz).imp_left ?_
  intro hs t ht
  have hlt : t < 2 * t := by linarith
  have hu := hs ht (ht.trans hlt) hlt
  dsimp only at hu
  rw [mul_assoc, mul_left_comm] at hu
  exact (mul_lt_mul_iff_right₀ ht).mp hu

end UniqueCFT
end
