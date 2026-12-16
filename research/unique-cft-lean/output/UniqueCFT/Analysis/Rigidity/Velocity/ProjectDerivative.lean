module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectTime
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectSlope

/-! Interpolating at the value of the scalar observable preserves
both the movement bound and half of the limiting logarithmic
derivative estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C M q R δ t : ℝ}

theorem curve_move (hq : q ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (ht : t ∈ Ioc (0:ℝ) R)
    (U : ℕ → E → E) (x : E) (hmove : ∀ i, ‖U i x-U 0 x‖ ≤ M) :
    ‖curve q R U t x-U 0 x‖ ≤ M := by
  obtain ⟨i,a,ha,_,_,he⟩ := curve_index hq hR ht U
  rw [he]
  exact within_interpolate ha (hmove i) (hmove _)

theorem curve_tail (hq : q ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (hδ : 0 ≤ δ)
    (V : E → E) (U : ℕ → E → E) (x : E) (ht : t ∈ Ioc (0:ℝ) R)
    (hlim : ∀ i, ‖V x-U i x‖ ≤ (2*δ/(1-q))*(q^i*R)) :
    ‖V x-curve q R U t x‖ ≤ (2*δ/(1-q)/q)*t := by
  obtain ⟨i,a,ha,hb,_,he⟩ := curve_index hq hR ht U
  rw [he]
  exact interpolate_tail hq hR hδ ha hb (hlim i) (hlim _)

theorem curve_derivative (hq : q ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (hδ : 0 ≤ δ) (_hC : 1 ≤ C)
    (V : E → E) (U : ℕ → E → E) (x : E) (ht : F x ∈ Ioc (0:ℝ) R)
    (hF : ‖fderiv ℝ F x‖ ≤ 1)
    (hlim : ∀ i, ‖V x-U i x‖ ≤ (2*δ/(1-q))*(q^i*R))
    (hder : (-Real.log (F x)-C)*F x ≤ fderiv ℝ F x (V x))
    (hlog : 2*(C+2*δ/(1-q)/q) ≤ -Real.log (F x)) :
    (-Real.log (F x)/2)*F x ≤ fderiv ℝ F x (curve q R U (F x) x) :=
  derivative_transfer ht.1 hF (curve_tail hq hR hδ V U x ht hlim) hder hlog

end UniqueCFT.Rigidity.Velocity.Pass
end
