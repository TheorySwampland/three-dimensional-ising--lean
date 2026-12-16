module

public import UniqueCFT.Analysis.Rigidity.Velocity.BallFiber
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Candidate rates at a fixed center velocity form a compact interval.
For a pair of radii a one-sided logarithmic comparison is a closed
affine constraint on the two rates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def candidates (F : E → ℝ) (C ε r : ℝ) (x u : E) : Set ℝ :=
  {k | Center F C x (u,k) ∧ ∀ y ∈ closedBall x r, Fitted F C ε r x y (u,k)}

theorem candidates_convex (F : E → ℝ) (C ε r : ℝ) (x u : E) :
    Convex ℝ (candidates F C ε r x u) := by
  intro k hk l hl a b ha hb he
  refine ⟨⟨hk.1.1,convex_Icc _ _ hk.1.2 hl.1.2 ha hb he⟩,fun y hy => ?_⟩
  have h : (a • u+b • u,a • k+b • l) ∈ compatible F C ε r x y :=
    compatible_convex F C ε r x y (show (u,k) ∈ compatible F C ε r x y from ⟨hk.1,hk.2 y hy⟩)
      (show (u,l) ∈ compatible F C ε r x y from ⟨hl.1,hl.2 y hy⟩) ha hb he
  rw [← add_smul,he,one_smul] at h
  exact h.2

theorem candidates_compact [FiniteDimensional ℝ E] (F : E → ℝ) (C ε r : ℝ) (x u : E) :
    IsCompact (candidates F C ε r x u) := by
  have he : candidates F C ε r x u = {k | Center F C x (u,k)} ∩
      ⋂ y ∈ closedBall x r, (fun k => (u,k)) ⁻¹' (compatible F C ε r x y) := by
    ext k
    exact ⟨fun h => ⟨h.1,mem_iInter₂.mpr fun y hy => ⟨h.1,h.2 y hy⟩⟩,
      fun h => ⟨h.1,fun y hy => (mem_iInter₂.mp h.2 y hy).2⟩⟩
  refine (isCompact_Icc (a := (1:ℝ)) (b := C)).of_isClosed_subset ?_ (fun _ h => h.1.2)
  rw [he]
  exact ((motion_closed F C x (continuous_const (y := u))).inter isClosed_Icc).inter
    (isClosed_iInter fun y => isClosed_iInter fun _ =>
      (compatible_compact F C ε r x y).isClosed.preimage (continuous_const.prodMk continuous_id))

def scalePair (F : E → ℝ) (C ε r s : ℝ) (x y z : E) : Set (E × ℝ × ℝ) :=
  {b | (b.1,b.2.1) ∈ compatible F C ε r x y ∧
    (b.1,b.2.2) ∈ compatible F C ε s x z ∧
    b.2.1 ≤ b.2.2 + ε + ε*max (Real.log s-Real.log r) 0}

theorem scalePair_convex (F : E → ℝ) (C ε r s : ℝ) (x y z : E) :
    Convex ℝ (scalePair F C ε r s x y z) := by
  intro u hu v hv a b ha hb he
  refine ⟨compatible_convex F C ε r x y hu.1 hv.1 ha hb he,
    compatible_convex F C ε s x z hu.2.1 hv.2.1 ha hb he,?_⟩
  let d := ε*max (Real.log s-Real.log r) 0
  change a*u.2.1+b*v.2.1 ≤ a*u.2.2+b*v.2.2 + ε + d
  have h₁ : u.2.1 ≤ u.2.2 + ε + d := hu.2.2
  have h₂ : v.2.1 ≤ v.2.2 + ε + d := hv.2.2
  linarith only [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb,
    congrArg (fun t => t*(ε+d)) he]

theorem scalePair_compact [FiniteDimensional ℝ E] (F : E → ℝ) (C ε r s : ℝ) (x y z : E) :
    IsCompact (scalePair F C ε r s x y z) := by
  let := FiniteDimensional.proper ℝ E
  have h : IsCompact (Icc (1:ℝ) C) := isCompact_Icc
  refine ((isCompact_closedBall (0:E) (C*‖x‖)).prod (h.prod h)).of_isClosed_subset ?_
    (fun _ hb => ⟨mem_closedBall_zero_iff.mpr hb.1.1.1.1,hb.1.1.2,hb.2.1.1.2⟩)
  have ha : Continuous (fun b : E × ℝ × ℝ => (b.1,b.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have hb : Continuous (fun b : E × ℝ × ℝ => (b.1,b.2.2)) :=
    continuous_fst.prodMk continuous_snd.snd
  exact ((compatible_compact F C ε r x y).isClosed.preimage ha).inter
    (((compatible_compact F C ε s x z).isClosed.preimage hb).inter
      (isClosed_le continuous_snd.fst ((continuous_snd.snd.add continuous_const).add continuous_const)))

end UniqueCFT.Rigidity.Velocity.Ball
end
