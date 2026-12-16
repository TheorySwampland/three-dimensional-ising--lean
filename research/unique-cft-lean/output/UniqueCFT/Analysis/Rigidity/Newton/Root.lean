module

public import UniqueCFT.Analysis.Rigidity.ContractionCompare
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-! The analytic residual is a positive quadratic form. Taking its
square root preserves the paths, the contraction and a usable length
exponent, since the residual is small near the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.LocalContraction

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] {v w : E → ℝ}

theorem sqrt (h : LocalContraction v) (hv : ∀ x, 0 ≤ v x)
    (hs : ∀ᶠ x in 𝓝 (0:E), v x ≤ 1) : LocalContraction (fun x => √(v x)) := by
  intro r hr
  obtain ⟨S,hn,hu,⟨q⟩,D,hD,α,hα,hp⟩ := h r hr
  refine ⟨S,hn,hu,?_,max (√D) D,lt_of_lt_of_le hD (le_max_right _ _),α,hα,?_⟩
  · refine ⟨⟨q.path,q.C,q.one,q.start,q.finish,q.stays,?_,q.speed,q.space⟩⟩
    intro t ht x hx
    have he := Real.sqrt_le_sqrt (q.height t ht x hx)
    rw [Real.sqrt_mul q.pos.le] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_self_iff.mpr (Or.inr q.one)) (Real.sqrt_nonneg _))
  filter_upwards [hp,hs] with x hx hx'
  obtain ⟨p,h₀,h₁,hm,hl⟩ := hx
  refine ⟨p,h₀,by rw [h₁,Real.sqrt_zero],?_,?_⟩
  · intro t ht
    have he := Real.sqrt_le_sqrt (hm t ht).2
    rw [Real.sqrt_mul hD.le] at he
    exact ⟨(hm t ht).1,he.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩
  intro s hs t ht
  exact (hl s hs t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow (hv x)
      (Real.le_sqrt_self_iff.mpr hx') hα.1.le) (Real.rpow_nonneg (hv x) _)
      (hD.le.trans (le_max_right _ _))) (abs_nonneg _))

theorem of_pairing (h : LocalContraction v) (hv : ∀ x, 0 ≤ v x)
    (hc : ContinuousAt v 0) (hz : v 0 = 0) (hw : ∀ x, 0 ≤ w x)
    (ha : ∃ A : ℝ, ∀ x, w x ≤ A*√(v x))
    (hb : ∃ B : ℝ, ∀ x, √(v x) ≤ B*w x) : LocalContraction w := by
  have hs : ∀ᶠ x in 𝓝 (0:E), v x ≤ 1 := hc.tendsto.eventually_le_const (by rw [hz]; exact one_pos)
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  apply (h.sqrt hv hs).compare (fun _ => Real.sqrt_nonneg _) hw
    (show 1 ≤ max 1 (max A B) from le_max_left _ _)
  exact .of_forall fun x =>
    ⟨(hA x).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
        (le_max_right _ _)) (Real.sqrt_nonneg _)),
      (hB x).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
        (le_max_right _ _)) (hw _))⟩

end UniqueCFT.Rigidity.LocalContraction
end
