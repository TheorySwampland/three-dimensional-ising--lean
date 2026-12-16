module

public import UniqueCFT.Lattice.Overlap.Localized.Dose
public import UniqueCFT.Lattice.Overlap.Profile
import Mathlib.Tactic.Linarith

/-! Detecting nearby sites by their positions in two charts. Far sites
need no amplitude bound, even when the lattice and report spaces grow. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory QFTInfra.Foundation Observation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure (Point 2)} {U : Set (Point 2)} {D I : Finset Site}
    {L : E →ₗᵢ[ℝ] Lp ℝ 2 μ} {v : ↥D → E} {a : ↥I → E}
    {ν : CriticalState} {R u H B : ℝ} {F G : Point 2 → Point 2} {x₀ : Point 2}

/-- The dose of one site depends only on its own amplitude bound. -/
theorem CellSupport.dose_at (h : CellSupport μ U F R (fun i => ⇑(L (v i))))
    (hR : 0 < R) (hm : μ ≤ volume) (hB : 0 ≤ B)
    (hf : ∀ x ∈ U, ∀ y ∈ U, ‖y - x‖ ≤ B * ‖F y - F x‖)
    (i : ↥D) (hA : ∀ᵐ x ∂μ, |L (v i) x| ≤ H / Real.sqrt (axialCorrelation ν ⌊R⌋₊)) :
    ‖v i‖ ^ 2 ≤ profileCost B H / varianceScale ν R := by
  let w (j : ↥D) := if j = i then v i else 0
  have hw : CellSupport μ U F R (fun j => ⇑(L (w j))) := by
    intro j
    by_cases he : j = i
    · simpa only [w,he,ite_true] using h i
    · simp only [w,ite_eq_right he,map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      exact fun hn => False.elim (hn hx)
  have hb (j : ↥D) : ∀ᵐ x ∂μ, |L (w j) x| ≤ H / Real.sqrt (axialCorrelation ν ⌊R⌋₊) := by
    by_cases he : j = i
    · simpa only [w,he,ite_true] using hA
    · simp only [w,ite_eq_right he,map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ,hA] with x hx hx'
      rw [hx, Pi.zero_apply, abs_zero]
      exact (abs_nonneg _).trans hx'
  simpa only [w,ite_true] using hw.dose hR hm hB hf hb (E := L) (v := w) (fun _ => .rfl) i

/-- Localized amplitudes and inverse chart control for an exterior
array. The width u is expressed in chart coordinates. -/
structure LocalCells (ν : CriticalState) (R u B H : ℝ) (x₀ : Point 2) (U : Set (Point 2))
    (F : Point 2 → Point 2) (L : E →ₗᵢ[ℝ] Lp ℝ 2 μ) (v : ↥D → E) : Prop where
  support : CellSupport μ U F R (fun i => ⇑(L (v i)))
  lower : ∀ x ∈ U, ∀ y ∈ U, ‖y - x‖ ≤ B * ‖F y - F x‖
  amplitude : ∀ i, ∀ᵐ x ∂μ, ‖x - x₀‖ ≤ 32 * B * u →
    |L (v i) x| ≤ H / Real.sqrt (axialCorrelation ν ⌊R⌋₊)

namespace LocalCells

private theorem add_dist {x y z : Point 2} {a b : ℝ}
    (h : ‖x - y‖ ≤ a) (h' : ‖y - z‖ ≤ b) : ‖x - z‖ ≤ a + b :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h h')

theorem model_near (h : LocalCells ν R u B H x₀ U F L v)
    (hR : 0 < R) (hu : 1 ≤ u * R) (hB : 0 ≤ B) (hx : x₀ ∈ U)
    {x : Point 2} (hclose : ‖x - F x₀‖ ≤ 4 * u) {j : ↥D}
    (hj : ‖latticePoint R⁻¹ j.val - x‖ ≤ R⁻¹) (i : ↥D)
    (hi : (latticeRadius (i.val - j.val) : ℝ) ≤ u * R) :
    ∀ᵐ y ∂μ, L (v i) y ≠ 0 → y ∈ U ∧ ‖y - x₀‖ ≤ 7 * B * u := by
  have hh : R⁻¹ ≤ u := by rw [← one_div]; exact (div_le_iff₀ hR).mpr hu
  have hij : ‖latticePoint R⁻¹ i.val - latticePoint R⁻¹ j.val‖ ≤ u := by
    rw [physical_lattice_distance hR]
    exact (div_le_iff₀ hR).mpr hi
  filter_upwards [h.support i] with y hy
  intro hn
  obtain ⟨hy,hy'⟩ := hy hn
  rw [norm_sub_rev] at hy'
  have ht := add_dist (hy'.trans hh) (add_dist hij (add_dist (hj.trans hh) hclose))
  refine ⟨hy,(h.lower _ hx _ hy).trans ?_⟩
  apply (mul_le_mul_of_nonneg_left ht hB).trans_eq
  ring

theorem input_near (h : LocalCells ν R u B H x₀ U G L a)
    (hR : 0 < R) (hu : 1 ≤ u * R) (hB : 0 ≤ B)
    {i : ↥D} (hi : ∀ᵐ y ∂μ, L (v i) y ≠ 0 → y ∈ U ∧ ‖y - x₀‖ ≤ 7 * B * u)
    {k : ↥I} (hk : ⟪v i, a k⟫ ≠ 0) :
    ∀ᵐ y ∂μ, L (a k) y ≠ 0 → ‖y - x₀‖ ≤ 9 * B * u := by
  have hh : R⁻¹ ≤ u := by rw [← one_div]; exact (div_le_iff₀ hR).mpr hu
  rw [inner_profiles (E := L) (x := v i) (y := a k) (.rfl) (.rfl)] at hk
  obtain ⟨z,hz,hz',hz''⟩ := ((frequently_ae_ne_zero_of_integral_ne_zero hk).and_eventually
    (hi.and (h.support k))).exists
  obtain ⟨hzu,hzn⟩ := hz' (left_ne_zero_of_mul hz)
  have hzg := (hz'' (right_ne_zero_of_mul hz)).2
  filter_upwards [h.support k] with y hy
  intro hn
  obtain ⟨hy,hy'⟩ := hy hn
  rw [norm_sub_rev] at hy'
  have hdist := add_dist (hy'.trans hh) (hzg.trans hh)
  apply (add_dist ((h.lower _ hzu _ hy).trans (mul_le_mul_of_nonneg_left hdist hB)) hzn).trans_eq
  ring

theorem siteDose (h : LocalCells ν R u B H x₀ U F L v)
    (h' : LocalCells ν R u B H x₀ U G L a) (hR : 0 < R) (hu : 1 ≤ u * R)
    (hm : μ ≤ volume) (hB : 0 ≤ B) (hH : 0 ≤ H) (hx : x₀ ∈ U) {x : Point 2}
    (hclose : ‖x - F x₀‖ ≤ 4 * u) {j : ↥D} (hj : ‖latticePoint R⁻¹ j.val - x‖ ≤ R⁻¹) :
    SiteDose ν (profileCost B H) u R R v a j := by
  have hu' := pos_of_mul_pos_left (zero_lt_one.trans_le hu) hR.le
  intro i hi
  have hn := h.model_near hR hu hB hx hclose hj i hi
  constructor
  · apply h.support.dose_at hR hm hB h.lower i
    filter_upwards [hn,h.amplitude i] with y hy hy'
    by_cases he : L (v i) y = 0
    · rw [he,abs_zero]
      positivity
    exact hy' ((hy he).2.trans (by gcongr; norm_num))
  · intro k hk
    apply h'.support.dose_at hR hm hB h'.lower k
    filter_upwards [h'.input_near hR hu hB hn hk,h'.amplitude k] with y hy hy'
    by_cases he : L (a k) y = 0
    · rw [he,abs_zero]
      positivity
    exact hy' ((hy he).trans (by gcongr; norm_num))

end LocalCells
end UniqueCFT.Overlap
end
