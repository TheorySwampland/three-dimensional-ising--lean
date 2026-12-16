module

public import UniqueCFT.Analysis.Rigidity.Velocity.PowerScale
public import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Add the origin and one point of prescribed norm to a finite
configuration. Their chord fixes the normalization used by all
vertices and all edges, independently of the sample geometry. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Power

open Set Metric
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {r C T ε : ℝ} {p V : ι → E}

def Matched (F : E → ℝ) (r C T ε : ℝ) (p V : ι → E) : Prop :=
  (∀ i, Fits r C T ε (p i) (V i) ∧ 0 ≤ fderiv ℝ F (p i) (V i)) ∧
  ∀ i j, Fits r C T ε (p j-p i) (V j-V i)

theorem normalized (hV : Linked F C ε p V) (h : Prescribed T ε p V)
    (hT : 1 ≤ T) (hε : 0 < ε) (z : ι) (hz : p z = 0)
    (b : ι × ι) (hr : ‖chord p b‖ = r) (hr' : r < 1)
    {κ : Type*} (j : κ → ι) (hp : ∀ i, ‖p (j i)‖ ≤ r/2) :
    Matched F r C T ε (p ∘ j)
      (fun i => (rate (chord p b) (chord V b))⁻¹ • V (j i)) := by
  have hv : V z = 0 := by
    have hu := (hV.vertex z).1
    rw [hz,norm_zero,mul_zero] at hu
    exact norm_eq_zero.mp (le_antisymm hu (norm_nonneg _))
  constructor
  · intro i
    have hd : ‖chord p (z,j i)‖ ≤ r := by
      rw [chord,hz,sub_zero]
      linarith only [hp i,norm_nonneg (p (j i))]
    have hf := fits hV h hT hε (z,j i) b hr hr' hd
    change Fits r C T ε (p (j i)-p z) (_ • (V (j i)-V z)) at hf
    rw [hz,hv,sub_zero,sub_zero] at hf
    refine ⟨hf,?_⟩
    rw [Function.comp_apply,map_smul,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (zero_le_one.trans (hV.bounds b).1)) (hV.vertex _).2.2
  intro i k
  rw [← smul_sub]
  exact fits hV h hT hε (j i,j k) b hr hr' ((norm_sub_le _ _).trans
    (by linarith only [hp i,hp k]))

theorem anchored [Fintype ι] [FiniteDimensional ℝ E] [Nontrivial E]
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hT : 1 ≤ T) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) R, ∀ p : ι → E,
      (∀ i, p i ∈ closedBall 0 (r/2)) → ∃ V, Matched F r C T ε p V := by
  obtain ⟨C,hC,R,hR,h⟩ := prescribed_ball (ι := ι ⊕ Bool) hF hz hn
    (zero_le_one.trans hT) hε
  refine ⟨C,hC,min R (1/2),lt_min hR (by positivity),?_⟩
  intro r hr p hp
  obtain ⟨a,ha⟩ := exists_norm_eq E hr.1.le
  have hr' := le_trans hr.2 (min_le_left R (1/2))
  let q : ι ⊕ Bool → E := Sum.elim p (fun b => if b then a else 0)
  have hq : ∀ i, q i ∈ closedBall 0 R := by
    rintro (i|b)
    · exact closedBall_subset_closedBall ((half_le_self hr.1.le).trans hr') (hp i)
    cases b
    · exact mem_closedBall_self hR.le
    exact mem_closedBall_zero_iff.mpr (ha.trans_le hr')
  obtain ⟨V,hV,hs⟩ := h q hq
  have h₀ : ‖chord q (.inr false,.inr true)‖ = r := by
    change ‖a-(0:E)‖ = r
    rwa [sub_zero]
  exact ⟨_,normalized hV hs hT hε (.inr false) rfl _ h₀
    (lt_of_le_of_lt (hr.2.trans (min_le_right _ _)) (by norm_num)) Sum.inl
    (fun i => mem_closedBall_zero_iff.mp (hp i))⟩

end UniqueCFT.Rigidity.Velocity.Power
end
