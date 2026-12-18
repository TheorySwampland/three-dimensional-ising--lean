module

public import StressTensor.Affine.Exchange.Column
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The loss per column at width h is h^(p+2), so counting h⁻³ columns
still leaves a strict positive power. A relative support enlargement d
costs at most d³, independently of the truncation radius and of p. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Mixing (SpinLocal shiftReading)
open UniqueCFT.Report.Response (size size_nonneg)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate translate_zero)

variable {ι : Type*} [Fintype ι] {x : ι → Site} {F H : ι → Reading}
    {ν : CriticalState} {b r t : ℕ} {G : Reading} {T : Finset Site} {y : Site}
    {K C p s R d : ℝ} {ρ : Point 2 → ℝ}

omit [Fintype ι] in
theorem LocalColumn.shift (h : LocalColumn ν r 0 x F) (y : Site) :
    LocalColumn ν r y (fun i => x i + y) (fun i => shiftReading y (F i)) := by
  have hloc (i) : SpinLocal (box r) (F i) := by simpa only [translate_zero] using h.support i
  refine ⟨fun i => (hloc i).shift y, fun i σ => h.even i (fun z => σ (z+y)), ?_, ?_⟩
  · intro i
    rw [(hloc i).integral_translate ν, h.zero]
  obtain ⟨e,he,hr⟩ := h.reflection
  refine ⟨e, fun i => ?_, fun i σ => ?_⟩
  · rw [he]; abel
  · refine Eq.trans ?_ (hr i (fun z => σ (z+y)))
    apply congrArg (F i)
    funext z
    change σ (y + (y - (z+y))) = σ (0 + (0-z) + y)
    congr 1
    abel

theorem cost_shift (h : LocalColumn ν r 0 x F) (s : ℝ) (y : Site) :
    cost ν s (fun i => x i + y) y (fun i => shiftReading y (F i)) = cost ν s x 0 F := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [offset, add_sub_cancel_right, sub_zero]
  exact congrArg (_ * ·) ((h.support i).abs.integral_translate ν y)

omit [Fintype ι] in
/-- Two nested localizations with the same centers have compatible
inversion permutations as soon as the centers are indexed injectively. -/
theorem LocalColumn.sub {l : ℕ} (h : LocalColumn ν r y x F) (k : LocalColumn ν l y x H)
    (hle : l ≤ r) (hx : Function.Injective x) :
    LocalColumn ν r y x (fun i => F i - H i) := by
  have hk (i : ι) : SpinLocal (translate y (box r)) (H i) := by
    refine (k.support i).mono (fun z hz => ?_)
    rw [ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.mem_translate] at hz ⊢
    exact ConstructiveQFT.Model.Ising3D.ScalingLimit.mem_box_iff_latticeRadius_le.mpr
      ((ConstructiveQFT.Model.Ising3D.ScalingLimit.mem_box_iff_latticeRadius_le.mp hz).trans hle)
  refine ⟨fun i σ τ e => congrArg₂ (· - ·) (h.support i σ τ e) (hk i σ τ e),
    fun i σ => congrArg₂ (· - ·) (h.even i σ) (k.even i σ), ?_, ?_⟩
  · intro i
    simp only [Pi.sub_apply]
    rw [integral_sub ((h.support i).integrable ν.val) ((hk i).integrable ν.val),
      h.zero, k.zero, sub_zero]
  obtain ⟨e,he,hr⟩ := h.reflection
  obtain ⟨f,hf,hs⟩ := k.reflection
  have hfe (i) : f i = e i := hx ((hf i).trans (he i).symm)
  exact ⟨e,he,fun i σ => by simp only [Pi.sub_apply, hr, hs, hfe]⟩

private theorem power_bound {h u : ℝ} (hh : 0 < h) (hu : 0 ≤ u)
    (hd : 1 ≤ d) (huh : u ≤ d*h) (hp : 1 < p) (hp' : p < 3/2) :
    h * u ^ (p+1) + h^2 * u ^ p ≤ 2 * h ^ (p+2) * d^3 := by
  have hd' := zero_le_one.trans hd
  have bound (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 3) : u ^ a ≤ d^3 * h^a := by
    have h₁ := Real.rpow_le_rpow hu huh ha
    rw [Real.mul_rpow hd' hh.le] at h₁
    apply h₁.trans
    have h₂ := Real.rpow_le_rpow_of_exponent_le hd ha'
    rw [Real.rpow_ofNat] at h₂
    exact mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hh.le _)
  apply (add_le_add (mul_le_mul_of_nonneg_left (bound (p+1) (by linarith)
    (by linarith)) hh.le) (mul_le_mul_of_nonneg_left (bound p (by linarith)
    (by linarith)) (sq_nonneg h))).trans_eq
  rw [Real.rpow_add_one hh.ne', Real.rpow_add hh, Real.rpow_two]
  ring

theorem relative_layer (gain : Gain ν b K p) (h : LocalColumn ν r y x F)
    (hr : 0 < r) (ht : b*r ≤ t)
    (hg : SpinLocal T G) (hT : ∀ i ∈ T, t ≤ latticeRadius (i-y))
    (hc : WindowBound ρ C) (hs : 0 < s) (hR : 0 < R)
    (hd : 1 ≤ d) (hrel : (r:ℝ)/t ≤ d*(s/R)) :
    |response ν ρ R x y F G| ≤
      (2*K*C*(s/R)^(p+2) * size ν G) * (d^3 * cost ν s x y F) := by
  have h₁ := layer_bound gain h hr ht hg hT hc hs hR
  have h₂ := power_bound (div_pos hs hR) (by positivity) hd hrel gain.exponent gain.upper
  exact h₁.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (mul_nonneg gain.pos.le hc.nonneg))
    (cost_nonneg ν _ _ _ _)) (size_nonneg ν G)).trans_eq (by ring))

end StressTensor.Affine.Exchange
end
