module

public import UniqueCFT.Conformal.Domain.Removal
public import UniqueCFT.Conformal.Domain.Algebra

/-! Uniform real localization for a family of bounded operators in one
fixed diamond. The heat frame is kept at a fixed physical scale while
the additional time smoothing is removed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter Set MeasureTheory
open scoped Topology ContDiff Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {U : OneParameterUnitaryGroup E} {M : ModularAction E} {P : Resolution M}
variable {S : Heat U} {W : Frame U} {G : Tube S 1}
variable {D D' : Set (E × E)} {h B : ℝ} {f : ℝ → ℝ}
variable {ι : Type*} {x y : ι → E}

/-- The same box sizes work across all approximants. Locations may
depend on the translation and on the approximant. -/
def UniformBox (W : Frame U) (G : Tube S 1) (D D' : Set (E × E))
    (x y : ι → E) (f : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ d L : ℝ, 0 < d ∧ 0 < L ∧
    ∀ a ∈ Ioo (-R) R, ∀ b ∈ Ioo (-R) R, ∀ c ∈ Ioo (-R) R,
    ∀ j, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ s ∈ tsupport f,
      EdgeBox D (G.orbit (W.move a b c (x j)) (h*s)) (G.orbit (W.move a b c (y j)) (h*s)) d L ∧
      EdgeBox D' (G.orbit (W.move a b c (x j)) (h*s)) (G.orbit (W.move a b c (y j)) (h*s)) d L

namespace UniformBox

variable (hl : UniformBox W G D D' x y f)
    (Q : Split P) (hm : EdgeBound Q.minus D) (hp : EdgeBound Q.plus D')
include hl Q hm hp

theorem physical (R : ℝ) (hR : 0 < R) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ a ∈ Ioo (-R) R, ∀ b ∈ Ioo (-R) R, ∀ c ∈ Ioo (-R) R,
      ∀ j, ‖x j‖ ≤ B → ‖y j‖ ≤ B → ∀ h : ℝ, 0 < h → h ≤ 1 →
        PhysicalTail P S f h (W.move a b c (x j)) B c₀ := by
  obtain ⟨d, L, hd, hL, hbox⟩ := hl R hR
  refine ⟨π * intervalRate d L ^ 3, mul_pos Real.pi_pos (pow_pos (intervalRate_pos hd hL) _), ?_⟩
  intro a ha b hb c hc j hx hy h hh hh' n s hs u hu hu'
  have hs₁ := G.bounded ((W.contract a b c _).trans hx) (h*s)
  have hs₂ := G.bounded ((W.contract a b c _).trans hy) (h*s)
  obtain ⟨h₁, h₂⟩ := hbox a ha b hb c hc j h hh hh' s hs
  have hpos := hp.tube Q.plus_bound hs₁ hs₂ h₂ hd hL hu hu' n
  have hneg := hm.tube Q.minus_bound hs₁ hs₂ h₁ hd hL hu hu' n
  rw [Tube.orbit, G.diagonal u hu hu', one_mul, one_mul] at hpos hneg
  rw [Q.high_eq]
  exact (norm_add_le _ _).trans ((add_le_add hpos hneg).trans_eq (by ring))

theorem local_tail (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (j : ι) (hx : ‖x j‖ ≤ B) (hy : ‖y j‖ ≤ B) (hh : 0 < h) (hh' : h ≤ 1) :
    W.LocalTail P (window U f h (x j)) := by
  intro R hR
  obtain ⟨c₀, hc₀, he⟩ := hl.physical Q hm hp (B := B) R hR
  refine ⟨tailCost (c₀ * h^3) f * B, ?_⟩
  intro a ha b hb c hc'
  have ht := he a ha b hb c hc' j hx hy h hh hh'
  rw [(W.preserves a b c).map_window hf.continuous hc]
  exact (ht.relative hh hh').window_tail hf hc hh ((W.contract _ _ _ _).trans hx)
    (by positivity)

end UniformBox
end UniqueCFT.Diamond.Domain
end
