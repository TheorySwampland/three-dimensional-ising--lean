module

public import UniqueCFT.Analysis.Signed.Definition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Passing a signed correlation estimate through a coupling

Both the lattice and the limiting law are marginals of one probability space.
The variables on that space agree with the original readings only almost
everywhere.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Signed

open MeasureTheory Filter

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {Q : Measure X} {T : Ω → X}
    {f g h j : Ω → ℝ} {F G H J : X → ℝ}

/-- The lift of a reading to the space used for the coupling. -/
structure Lifted (T : Ω → X) (P : Measure Ω) (Q : Measure X) (f : Ω → ℝ) (F : X → ℝ) : Prop where
  measurable : AEStronglyMeasurable F Q
  agrees : f =ᵐ[P] F ∘ T

namespace Lifted

theorem integral (hf : Lifted T P Q f F) (hT : MeasurePreserving T P Q) :
    (∫ x, f x ∂P) = ∫ x, F x ∂Q := by
  refine (integral_congr_ae hf.agrees).trans ?_
  rw [← hT.map_eq]
  exact (integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact hf.measurable)).symm

theorem size_eq (hf : Lifted T P Q f F) (hT : MeasurePreserving T P Q) :
    size P f = size Q F := by
  refine integral (f := fun x => |f x|) (F := fun x => |F x|) ⟨?_, ?_⟩ hT
  · simpa only [Real.norm_eq_abs] using hf.measurable.norm
  · filter_upwards [hf.agrees] with x hx
    exact congrArg abs hx

theorem cov_eq (hf : Lifted T P Q f F) (hh : Lifted T P Q h H)
    (hT : MeasurePreserving T P Q) : cov P f h = cov Q F H := by
  have he : Lifted T P Q (fun x => f x * h x) (fun x => F x * H x) :=
    ⟨hf.measurable.mul hh.measurable, hf.agrees.mul hh.agrees⟩
  rw [cov, cov, he.integral hT, hf.integral hT, hh.integral hT]

theorem pair (hf : Lifted T P Q f F) (hh : Lifted T P Q h H)
    (hT : MeasurePreserving T P Q) {C : ℝ} : Pair P C f h ↔ Pair Q C F H := by
  rw [Pair, Pair, hf.cov_eq hh hT, hf.size_eq hT, hh.size_eq hT]

theorem minor (hf : Lifted T P Q f F) (hg : Lifted T P Q g G)
    (hh : Lifted T P Q h H) (hj : Lifted T P Q j J)
    (hT : MeasurePreserving T P Q) {D : ℝ} : Minor P D f g h j ↔ Minor Q D F G H J := by
  rw [Minor, Minor, hf.cov_eq hh hT, hg.cov_eq hj hT, hf.cov_eq hj hT, hg.cov_eq hh hT,
    hf.size_eq hT, hg.size_eq hT, hh.size_eq hT, hj.size_eq hT]

end Lifted
end UniqueCFT.Signed

end
