module

public import UniqueCFT.Conformal.Transfer.TimeRectangle

/-! Holomorphicity of ordered products with three time intervals.
No operator-norm analyticity is assumed at the edge of the strip. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick.TimeWindow

open Complex Diamond.Domain
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d h : ℝ} {f : ℂ → E}

/-- Analytic in the open rectangle, continuous up to the vertical side. -/
structure Regular (d h : ℝ) (f : ℂ → E) : Prop where
  hol : DifferentiableOn ℂ f (rectangle d h)
  cont : ContinuousOn f (edge d h)

theorem constant (x : E) : Regular d h (fun _ => x) :=
  ⟨differentiableOn_const _,continuousOn_const⟩

theorem Regular.map {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (hf : Regular d h f) (T : E →L[ℂ] Y) :
    Regular d h (fun z => T (f z)) :=
  ⟨T.differentiable.comp_differentiableOn hf.hol,T.continuous.comp_continuousOn hf.cont⟩

theorem Regular.act (hf : Regular d h f) (A : TubeAxis E) (p : ℂ → ℂ)
    (hp : Differentiable ℂ p) (hi : ∀ z ∈ rectangle d h, 0 < (p z).im)
    (hb : ∀ z ∈ edge d h, 0 ≤ (p z).im) :
    Regular d h (fun z => A.act (p z) (f z)) := by
  refine ⟨fun z hz => ?_, axis_continuous A hp.continuous.continuousOn hf.cont hb⟩
  exact (axis_apply A (hp z) (hf.hol.differentiableAt (open_rectangle.mem_nhds hz))
    (hi z hz)).differentiableWithinAt

theorem Regular.forward (hf : Regular d h f) (A : TubeAxis E) :
    Regular d h (fun z => A.act (z*I) (f z)) :=
  hf.act A _ (by fun_prop) (fun z hz => by simpa using hz.1.1)
    (fun z hz => by simpa using hz.1.1)

theorem Regular.remaining (hf : Regular d h f) (A : TubeAxis E) :
    Regular d h (fun z => A.act (((h : ℂ)-z)*I) (f z)) :=
  hf.act A _ (by fun_prop) (fun z hz => by simpa using sub_pos.mpr hz.1.2)
    (fun z hz => by simpa using sub_nonneg.mpr hz.1.2.le)

def positiveOrder (A : TubeAxis E) (B M : E →L[ℂ] E) (ξ η : E) (z : ℂ) : ℂ :=
  ⟪ξ,B (A.act (z*I) (M η))⟫_ℂ

def negativeOrder (A : TubeAxis E) (B M : E →L[ℂ] E) (ξ η : E) (h : ℝ) (z : ℂ) : ℂ :=
  ⟪ξ,A.act (((h : ℂ)-z)*I)
    (M (A.act (z*I) (B (A.act (((h : ℂ)-z)*I) η))))⟫_ℂ

theorem positiveOrder_regular (A : TubeAxis E) (B M : E →L[ℂ] E) (ξ η : E) :
    Regular d h (positiveOrder A B M ξ η) :=
  (((constant (M η)).forward A).map B).map (innerSL ℂ ξ)

theorem negativeOrder_regular (A : TubeAxis E) (B M : E →L[ℂ] E) (ξ η : E) :
    Regular d h (negativeOrder A B M ξ η h) :=
  ((((((constant η).remaining A).map B).forward A).map M).remaining A).map (innerSL ℂ ξ)

end UniqueCFT.GNS.Spectrum.Wick.TimeWindow
end
