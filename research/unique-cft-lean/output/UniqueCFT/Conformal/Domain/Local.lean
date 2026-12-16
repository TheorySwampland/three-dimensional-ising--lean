module

public import UniqueCFT.Conformal.Domain.Propagation
public import UniqueCFT.Conformal.Domain.Uniform

/-! The actual real switching condition for the graph argument. Every
bounded set of translates has two uniformly sized real boxes for the
Tomita estimates. One open box of smoothed translates is a commutant
orbit. The other translates then follow by analytic continuation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter Set
open scoped Topology ContDiff Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {U : OneParameterUnitaryGroup E} {M : ModularAction E} {P : Resolution M}
variable {S : Heat U} {h : ℝ} {D D' : Set (E × E)} {x y : E} {f : ℝ → ℝ}
variable {W : Frame U} {G : Tube S h}

namespace Frame

/-- Locality for a bounded set of real translates. The uniform sizes
may shrink as the real translation range grows. -/
def Localized (W : Frame U) (G : Tube S h) (D D' : Set (E × E)) (x y : E) (f : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ d L : ℝ, 0 < d ∧ 0 < L ∧
    ∀ a ∈ Ioo (-R) R, ∀ b ∈ Ioo (-R) R, ∀ c ∈ Ioo (-R) R,
      G.LocalBoxes D D' (W.move a b c x) (W.move a b c y) f d L

theorem Localized.tail (hl : W.Localized G D D' x y f)
    (Q : Split P) (hm : EdgeBound Q.minus D) (hp : EdgeBound Q.plus D')
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hh : 0 < h) :
    W.LocalTail P (window U f h x) := by
  intro R hR
  obtain ⟨d, L, hd, hL, hbox⟩ := hl R hR
  refine ⟨tailCost (π * (intervalRate d L)^3) f * max ‖x‖ ‖y‖, ?_⟩
  intro a ha b hb c hcv
  have hx := (W.contract a b c x).trans (le_max_left ‖x‖ ‖y‖)
  have hy := (W.contract a b c y).trans (le_max_right ‖x‖ ‖y‖)
  have ht := (hbox a ha b hb c hcv).thermal Q hm hp hx hy hd hL
  rw [(W.preserves a b c).map_window hf.continuous hc]
  exact ht.window_tail hf hc hh hx (mul_pos Real.pi_pos (pow_pos (intervalRate_pos hd hL) _))

/-- Density for the joint graph from locality and the two edge bounds. -/
theorem Localized.graphApprox (hl : W.Localized G D D' x y f)
    (Q : Split P) (L : ComplexAction M) (hm : EdgeBound Q.minus D) (hp : EdgeBound Q.plus D')
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hh : 0 < h)
    (ho : W.LocalOrbit L (window U f h x)) (a b c : ℝ) :
    M.GraphApprox (energy U) U.generatorDomain (W.move a b c (window U f h x)) :=
  (hl.tail Q hm hp hf hc hh).graphApprox Q L
    (window_mem U (hf.of_le (by simp)) hc hh.ne' x) ho a b c

/-- No assumption on the location of the original window inside the
large diamond is needed for graph approximation. -/
theorem Localized.graphApprox_zero (hl : W.Localized G D D' x y f)
    (Q : Split P) (L : ComplexAction M) (hm : EdgeBound Q.minus D) (hp : EdgeBound Q.plus D')
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hh : 0 < h)
    (ho : W.LocalOrbit L (window U f h x)) (hw : ∀ v, W.move 0 0 0 v = v) :
    M.GraphApprox (energy U) U.generatorDomain (window U f h x) := by
  simpa only [hw] using hl.graphApprox Q L hm hp hf hc hh ho 0 0 0

end Frame
end UniqueCFT.Diamond.Domain
end
