module

public import UniqueCFT.Geometry.Wedge.Plateau
public import UniqueCFT.Geometry.Wedge.Ray
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# From compact profile shifts to the ordinary null translation

The plateau limit uses continuity of the modular action along a single
decreasing family of algebras, independently of the moving backgrounds
in the corner argument.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Filter MeasureTheory
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem Path.strongLimit {D : Modular H} {M A : VonNeumannAlgebra H}
    {B : ℕ → VonNeumannAlgebra H} {U : Flow (Motion H)} {V : ℕ → Flow (Motion H)}
    (h : Path D M A U) (k : ∀ n, Path D M (B n) (V n))
    (hl : ∀ r, 0 < r → StrongLimit (fun n => D.boost (B n) r) atTop (D.boost A r))
    (t : ℝ) : StrongLimit (fun n => V n t) atTop (U t) := by
  have hc (r : ℝ) : StrongLimit (fun _ : ℕ => (D.boost M r)⁻¹) atTop (D.boost M r)⁻¹ :=
    fun _ => tendsto_const_nhds
  rcases le_total t 0 with ht | ht
  · have hr : 0 < 1-t := by linarith
    have hv := (hl _ hr).mul (hc (1-t))
    simp only [fun n => (k n).ratio hr, h.ratio hr, sub_sub_cancel, mul_assoc,
      mul_inv_cancel, mul_one] at hv
    exact hv
  · have hr : 0 < (t+1)⁻¹ := inv_pos.mpr (by linarith)
    have hv := (hc (t+1)⁻¹).mul (hl _ hr)
    simp only [fun n => (k n).ratio_right hr, h.ratio_right hr, inv_inv,
      add_sub_cancel_right] at hv
    exact hv

variable {S : System H} {c : ℝ}

/-- Only the one decreasing family obtained by exhausting the constant
cut is needed for this step. -/
def PlateauLimit (S : System H) (c : ℝ) : Prop :=
  ∀ r, 0 < r → StrongLimit (fun n => S.modular.boost (S.net.cut (plateau c n)) r) atTop
    (S.modular.boost (S.net.cut (const c)) r)

theorem PlateauLimit.strong (h : PlateauLimit S c) (hc : 0 ≤ c) (t : ℝ) :
    StrongLimit (fun n => S.flow (plateau c n) t) atTop (S.weyl.vertical (c*t)) :=
  (S.flat_path c).strongLimit
    (fun n => S.path (Allowed.bounded (plateau.bounds hc n))) h t

theorem vertical {μ : Measure ℝ} [μ.IsAddLeftInvariant] [μ.IsOpenPosMeasure]
    {A : Flow (Motion H)} (D : CutData S) (hc : 0 < c)
    (R : ∀ n, Ray S A (plateau c n) μ)
    (ha : StronglyContinuous A)
    (he : ∀ n, StronglyContinuous (S.flow (plateau c n)))
    (hl : PlateauLimit S c)
    (t z : ℝ) : A t * S.weyl.vertical z = S.weyl.vertical (Real.exp t*z) * A t := by
  have hu (n : ℕ) := (R n).scale D ha (he n) (plateau.continuous c n) (plateau.bounded hc.le n)
  have hv : ∀ z, StrongLimit (fun n => S.flow (plateau c n) z) atTop
      (S.weyl.vertical.scale c z) := hl.strong hc.le
  have hw := scale_limit (V := fun n => S.flow (plateau c n)) hu hv t (z/c)
  change A t * S.weyl.vertical (c*(z/c)) = S.weyl.vertical (c*(Real.exp t*(z/c))) * A t at hw
  rwa [show c*(z/c) = z by field_simp, show c*(Real.exp t*(z/c)) = Real.exp t*z by field_simp] at hw

end UniqueCFT.Geometry.Wedge
end
