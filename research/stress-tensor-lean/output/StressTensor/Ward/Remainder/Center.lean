module

public import StressTensor.Ward.Remainder.Far
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The per-center estimate. The full noisy reading is compared with
the local one on the same sample. Removing a single small magnetic
neighborhood costs its full 9/4 power. On the rest of the product the
local reading is exactly noiseless. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Remainder

open MeasureTheory QFTModel.Ising3D
open UniqueCFT.Observation (L2Bound)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (mem_translate)
open Affine.Exchange (pairing Gain)
open Contact (physicalBox)

variable {ν : CriticalState} {D : Finset Site} {s n m b : ℕ} {a B C t e K p M R : ℝ}
    {o : Site} {U : Variation} {V : ℝ → Site → Variation} {v : Fin m → Site → ℝ}

theorem trim (ν : CriticalState) (D : Finset Site) (o : Site) (U : Variation)
    (v : Fin m → Site → ℝ) (hs : 0 < s) (hn : ⌊(s:ℝ)*M⌋₊ < n) :
    anchored ν (window_subset D s M o) s o U (outside o n v) =
      pairing ν (spinCell ν (window D s M o) s o U) (magnetic D (outside o n v)) := by
  apply truncated_exterior _ _ _ _ _ _ _ (fun x _ => (Affine.strength_pos ν s hs x).ne')
  intro j x hx
  have he := mem_box_iff_latticeRadius_le.mp (mem_translate.mp (Finset.mem_inter.mp hx).2)
  exact ite_eq_right (not_le.mpr (lt_of_le_of_lt he hn))

theorem local_estimate (h : Removal ν D s v a C) (hc : 0 < C) (ha : 0 < a)
    (hs : 0 < s) (hM : 1 ≤ M) (hn : ⌊(s:ℝ)*M⌋₊ < n) (hn' : a*n ≤ 1)
    (he : 0 < e) (hu : e < 9/4) (hK : 0 < K)
    (hm : Masks ν (window D s M o) s U B)
    (hr : Remote ν o n (spinCell ν (window D s M o) s o U) e (K*(B+B))) :
    |anchored ν (window_subset D s M o) s o U v| ≤
      (2*C*(1+K*cost e))*B*(a*n)^e := by
  have hs' := (window_size hs hM).trans hn.le
  have hB := (hm Finset.univ).nonneg
  have h₁ := near_error _ (hm.reading (window_subset D s M o) o) h hs' hn'
  have h₂ := recover (F := spinCell ν (window D s M o) s o U) h hc ha he hu
    (by positivity : 0 ≤ K*(B+B)) (hs.trans_le hs') hs'
    hn' (Affine.cell_local _ _ _ _ _ _ _) hr
  rw [← trim ν D o U v hs hn] at h₂
  have ht := abs_add_le (anchored ν (window_subset D s M o) s o U v -
    anchored ν (window_subset D s M o) s o U (outside o n v))
    (anchored ν (window_subset D s M o) s o U (outside o n v))
  rw [sub_add_cancel] at ht
  have h₃ : (a*n)^(9/4:ℝ) ≤ (a*n)^e :=
    Real.rpow_le_rpow_of_exponent_ge (by have := hs.trans_le hs'; positivity) hn' hu.le
  refine ht.trans ((add_le_add (h₁.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₃ hc.le) (by positivity))) h₂).trans_eq ?_)
  ring

theorem center (h : Removal ν (physicalBox R a) s v a C)
    (g : Gain ν b K p) (hc : 0 < C) (ha : 0 < a) (hR : 16 ≤ R)
    (hs : Odd s) (hM : 1 ≤ M) (hn : a*(reach b s M) ≤ 1) (hs' : a*(s*M) ≤ 1)
    (he : 0 < e) (hu : e < 9/4) (hr : Quadratic.Remote R V)
    (hp : e ≤ p ∨ (InversionOdd o (V a o) ∧ e ≤ p+1))
    (hm : Masks ν (window (physicalBox R a) s M o) s (V a o) B)
    (ht : L2Bound (ν.val.toMeasure.prod (noise (physicalBox R a)))
      (fun x => reading ν (Finset.Subset.refl (physicalBox R a)) s o (V a o) x -
        reading ν (window_subset (physicalBox R a) s M o) s o (V a o) x) t) :
    |anchored ν (Finset.Subset.refl (physicalBox R a)) s o (V a o) v| ≤
      t*C + (2*C*(1+K*cost e))*B*(a*reach b s M)^e := by
  have h₁ := tail_error _ ht (hm.reading (window_subset _ _ _ _) o) h.full
  have h₂ := local_estimate h hc ha hs.pos hM (reach_gt hs.pos hM g.factor)
    hn he hu g.pos hm (remote_window g hs hM he hp hr hR ha hs' hm)
  have ht' := abs_add_le (anchored ν (Finset.Subset.refl (physicalBox R a)) s o (V a o) v -
    anchored ν (window_subset (physicalBox R a) s M o) s o (V a o) v)
    (anchored ν (window_subset (physicalBox R a) s M o) s o (V a o) v)
  rw [sub_add_cancel] at ht'
  exact ht'.trans (add_le_add h₁ h₂)

end StressTensor.Ward.Remainder
end
