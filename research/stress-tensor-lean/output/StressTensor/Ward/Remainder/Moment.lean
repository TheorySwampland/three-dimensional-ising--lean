module

public import StressTensor.Ward.Remainder.Basic
public import StressTensor.Affine.Mass
public import StressTensor.Affine.Relay
public import StressTensor.Local.Update
import Mathlib.Tactic.Ring

/-! Pass a uniform bound for every reveal mask to the centered
one-cell reading on the original product measure. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Remainder

open Filter MeasureTheory QFTModel.Ising3D
open UniqueCFT.Observation (L2Bound integral_abs_le_of_sq)
open StressTensor.Affine (prior signal select score visible strength label origin)

variable {ν : CriticalState} {D E : Finset Site} {s m : ℕ} {B C : ℝ}
    {o : Site} {U : Variation} {v : Fin m → Site → ℝ}

def Masks (ν : CriticalState) (E : Finset Site) (s : ℕ) (U : Variation) (B : ℝ) : Prop :=
  ∀ T : Finset ↥E, L2Bound
    (Local.reportLaw (prior ν E) (fun w => select T (signal E (strength ν s) w) 0))
    (score ν E (strength ν s) U.1 U.2) B

def spinCell (ν : CriticalState) (E : Finset Site) (s : ℕ) (o : Site) (U : Variation) :=
  Affine.cell ν E (strength ν s) U.1 U.2 (label E s o) (origin E s o)

theorem Masks.cell (h : Masks ν E s U B) (o : Site) :
    UniqueCFT.Report.Response.size ν (spinCell ν E s o U) ≤ B+B := by
  have hi := Affine.cell_bound (label E s o) (origin E s o) h
  exact integral_abs_le_of_sq hi.memLp hi.nonneg hi.integral_le

theorem Masks.increment (h : Masks ν E s U B) (o : Site) :
    L2Bound (Affine.law ν E)
      (Affine.increment ν E (strength ν s) U.1 U.2 (label E s o) (origin E s o)) (B+B) := by
  let X := fun A x => score ν E (strength ν s) U.1 U.2 (Affine.Y E (strength ν s) (label E s o) A x)
  have hx (A) : L2Bound (Affine.law ν E) (X A) B :=
    (h (visible E (label E s o) A)).comp (Affine.Y_preserving ν E (strength ν s) (label E s o) A)
  exact Affine.average_bound (F := X) (origin E s o)
    (fun P _ => (hx (insert (origin E s o) P)).sub (hx P))

theorem Masks.reading (h : Masks ν E s U B) (hE : E ⊆ D) (o : Site) :
    L2Bound (ν.val.toMeasure.prod (noise D))
      (Remainder.reading ν hE s o U) (B+B) := by
  have hi := Affine.center_bound (h.increment o)
  rw [reveal_mean] at hi
  exact hi.comp ((Affine.pattern_preserving ν E).prod (restrictNoise_preserving hE))

theorem anchored_prod (hE : E ⊆ D)
    (h : MemLp (reading ν hE s o U) 2 (ν.val.toMeasure.prod (noise D)))
    (hv : MemLp (probes D (strength ν s) v) 2 (ν.val.toMeasure.prod (noise D))) :
    anchored ν hE s o U v =
      ∫ x, reading ν hE s o U x * probes D (strength ν s) v x
        ∂ν.val.toMeasure.prod (noise D) :=
  (integral_prod _ (h.integrable_mul hv)).symm

theorem tail_error (hE : E ⊆ D) {A : ℝ}
    (ht : L2Bound (ν.val.toMeasure.prod (noise D))
      (fun x => reading ν (Finset.Subset.refl D) s o U x - reading ν hE s o U x) A)
    (h : L2Bound (ν.val.toMeasure.prod (noise D)) (reading ν hE s o U) B)
    (hv : L2Bound (ν.val.toMeasure.prod (noise D)) (probes D (strength ν s) v) C) :
    |anchored ν (Finset.Subset.refl D) s o U v - anchored ν hE s o U v| ≤ A*C := by
  have hi := (ht.add h).memLp
  simp only [sub_add_cancel] at hi
  rw [anchored_prod _ hi hv.memLp,anchored_prod _ h.memLp hv.memLp, ← integral_sub]
  · simp_rw [← sub_mul]
    exact Local.pair_l2 ht hv
  · exact hi.integrable_mul hv.memLp
  exact h.memLp.integrable_mul hv.memLp

theorem near_error (hE : E ⊆ D) {a : ℝ} {n : ℕ}
    (h : L2Bound (ν.val.toMeasure.prod (noise D)) (reading ν hE s o U) B)
    (hv : Removal ν D s v a C) (hn : s ≤ n) (hn' : a*n ≤ 1) :
    |anchored ν hE s o U v - anchored ν hE s o U (outside o n v)| ≤
      B*(C*(a*n)^(9/4:ℝ)) := by
  have hd := hv.difference o n hn hn'
  have hi := (hv.full.sub hd).memLp
  simp only [sub_sub_cancel] at hi
  rw [anchored_prod _ h.memLp hv.full.memLp,anchored_prod _ h.memLp hi,← integral_sub]
  · simp_rw [← mul_sub]
    exact Local.pair_l2 h hd
  · exact h.memLp.integrable_mul hv.full.memLp
  exact h.memLp.integrable_mul hi

end StressTensor.Ward.Remainder
end
