module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectFieldZero
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveAnchor
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveVectorMotion
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveVectorTransfer
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveSquareData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A velocity field defined even at the zeros of the residual.
Besides the terminal estimates it preserves the radial logarithmic
profile everywhere. The edge comparison needs just one positive
endpoint, in either orientation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set Metric LogBound
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E}

theorem vector_field_zero (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (η ε : ℝ) (hη : η ∈ Ioo (0:ℝ) 1) (he : 0 < ε) :
    ∃ D > (0:ℝ), ∃ R > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) R,
      ∃ U : E → E, U 0 = 0 ∧ ∀ x ∈ closedBall 0 r,
      ‖U x‖ ≤ 1 ∧ (‖x‖ = r → 0 < ⟪x,U x⟫) ∧
      ‖U x-frequency x • x‖ ≤ D*‖x‖ ∧
      ‖fderiv ℝ f x (U x)‖ ≤ D*‖f x‖^(1-η) ∧
      (-Real.log (‖f x‖^2))/2*‖f x‖^2 ≤ fderiv ℝ (fun z => ‖f z‖^2) x (U x) ∧
      ∀ y ∈ closedBall 0 r, 0 < max (‖f x‖^2) (‖f y‖^2) →
        -ε*(-Real.log (max (‖f x‖^2) (‖f y‖^2)))*‖y-x‖^2 ≤ ⟪y-x,U y-U x⟫ := by
  obtain ⟨hF,B,hB,R,hR,hb⟩ := square_data hf hz
  obtain ⟨C,hC,D,hD,ρ,hρ,h⟩ := vector_motion hf hz hη.1
  have hc := zero_le_one.trans hC
  obtain ⟨q,hq,δ,hd,hr⟩ := Motion.allocate h.located hC hD (Nat.succ_pos (Module.finrank ℝ E))
  have h₀ : (fun y => ‖f y‖^2) 0 = 0 := by simp [hz]
  let H := located (vectorTerminal f C η) C
  obtain ⟨M,hM,t,ht,hu⟩ := Pass.field_zero H hq hd le_rfl hF h₀
    (fun _ => sq_nonneg _) hC he hρ (fun r h' n => hr n r h') (fun x _ v hv =>
      ((vectorTerminal_iff f C η x v).mp ((located_exact hc).mp hv).1).1)
  have hC' := zero_lt_one.trans_le hC
  refine ⟨C+2*B*M,by positivity,min R t,lt_min hR ht,fun r hs => ?_⟩
  obtain ⟨U,hU⟩ := hu r ⟨hs.1,hs.2.trans (min_le_right _ _)⟩
  refine ⟨U,?_,fun x hx => ?_⟩
  · obtain ⟨_,_,⟨V,hV,hd₀⟩,_⟩ := hU 0 (mem_closedBall_self hs.1.le)
    have hv₀ := located_zero hc hV
    simpa only [hv₀,hz,sub_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,
      norm_le_zero_iff] using hd₀
  obtain ⟨h₁,h₂,⟨V,hV,hUV⟩,h₃,h₄⟩ := hU x hx
  have hx' := closedBall_subset_closedBall (hs.2.trans (min_le_left _ _)) hx
  obtain ⟨hx₁,hx₂,hx₃⟩ := hb x hx'
  obtain ⟨hV₁,hV₂⟩ := (located_exact hc).mp hV
  obtain ⟨hu₁,hu₂⟩ := (vectorTerminal_iff f C η x V).mp hV₁
  refine ⟨h₁,h₂,?_,(vector_transfer hx₁ hx₂ hx₃ hM.le hη.1.le hUV hu₁ hu₂).2,h₃,h₄⟩
  have hle : ‖f x‖ ≤ B*‖x‖ := by
    simpa only [hz,sub_zero] using
      (convex_closedBall (0:E) R).norm_image_sub_le_of_norm_fderiv_le
        (fun z h => (hb z h).1) (fun z h => (hb z h).2.2)
        (mem_closedBall_self hR.le) hx'
  have hh : ‖f x‖^2 ≤ B*‖x‖ := by
    rw [sq]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx₂).trans hle
  refine (norm_sub_le_norm_sub_add_norm_sub _ V _).trans ((add_le_add
    (hUV.trans (mul_le_mul_of_nonneg_left hh hM.le)) hV₂).trans ?_)
  linarith only [mul_nonneg (mul_nonneg hB.le hM.le) (norm_nonneg x)]

end UniqueCFT.Rigidity.Velocity.Grove
end
