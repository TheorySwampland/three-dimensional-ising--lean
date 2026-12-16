module

public import UniqueCFT.Conformal.Modular.Limit.Base
public import UniqueCFT.Analysis.Modular.Limit.Decreasing

/-!
# The modular plateau limit and translation scaling

Only the ordinary wedge boost needs identification with a standard
subspace. Compact-plateau paths are automatically continuous and
the decreasing limit gives the ordinary translation at every time.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Geometry.Wedge Filter MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : System E} {c : ℝ}

theorem Realized.plateauLimit (h : Realized S.modular (S.net.cut 0))
    (D : CutData S) (hc : 0 ≤ c) : PlateauLimit S c := by
  intro r hr
  have hN (n : ℕ) := h.path (S.path (Allowed.bounded (plateau.bounds hc n)))
  have hM := h.path (S.flat_path c)
  have hm : Antitone (fun n => S.net.cut (plateau c n)) :=
    S.net.cut_anti.comp_monotone (plateau.mono c)
  simp only [fun n => (hN n).boost r hr, hM.boost r hr]
  exact decreasing_motion hM.cyclic hM.cocyclic (fun n => (hN n).cyclic)
    (fun n => (hN n).cocyclic) hm (plateau.intersection D hc) (Real.log r)

theorem Realized.vertical {μ : Measure ℝ} [μ.IsAddLeftInvariant] [μ.IsOpenPosMeasure]
    {A : Flow (Motion E)} (h : Realized S.modular (S.net.cut 0))
    (D : CutData S) (hc : 0 < c) (R : ∀ n, Ray S A (plateau c n) μ)
    (ha : StronglyContinuous A) (t z : ℝ) :
    A t * S.weyl.vertical z = S.weyl.vertical (Real.exp t*z) * A t :=
  Geometry.Wedge.vertical D hc R ha
    (fun n => h.flow (S.path (Allowed.bounded (plateau.bounds hc.le n))))
    (h.plateauLimit D hc.le) t z

end UniqueCFT.Modular
end
