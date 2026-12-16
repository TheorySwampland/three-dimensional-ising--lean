module

public import UniqueCFT.Analysis.Rigidity.Velocity.Branch
public import UniqueCFT.Analysis.Rigidity.Velocity.LogReference
public import UniqueCFT.Analysis.Rigidity.Velocity.LogExtension
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! All continuations have the same first-order prediction on a ball
specified by an earlier pair. No constant depends on how many
branches leave the shared prefix. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Branch

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {n k : ℕ} {F : E → ℝ} {C ε : ℝ}
    {U : Route S → E → E} {q r : Route S} {y z : E}

def center (q : Route S) (k : ℕ) : E := (q k false).val
def radius (q : Route S) (k : ℕ) := ‖(q k true).val - center q k‖

theorem Fields.prediction (h : Fields S (logRule F C ε) n U)
    (he : 0 ≤ ε) (hk : k < n) (q : Route S) :
    ∃ v : E, ∃ a ∈ Icc (1:ℝ) C, ∀ r, Common q r k → ∀ y ∈ S,
      ‖y-center q k‖ ≤ radius q k →
      ‖(U r y-v)-a • (y-center q k)‖ ≤ 2*ε*radius q k := by
  obtain ⟨W,hw⟩ := h k hk q
  let b : (Bool ⊕ Unit) × (Bool ⊕ Unit) := (.inl false,.inl true)
  let a : (Bool ⊕ Unit) × (Bool ⊕ Unit) := (.inl false,.inr ())
  refine ⟨W false,rate ((q k true).val-center q k) (W true-W false),?_,?_⟩
  · exact (hw q (fun _ _ => rfl) _ (q k false).property).1.bounds b
  intro r hr y hy h₀
  have hv := hw r hr y hy
  exact LogRates.reference hv.2 hv.1 he (a := a) (b := b) h₀

theorem Fields.edge (h : Fields S (logRule F C ε) n U) (he : 0 ≤ ε)
    (hk : k < n) (hs : Common q r k) (hy : y ∈ S) (hz : z ∈ S)
    (h₁ : ‖y-center q k‖ ≤ radius q k) (h₂ : ‖z-center q k‖ ≤ radius q k) :
    ‖z-y‖^2 - 4*ε*radius q k*‖z-y‖ ≤ ⟪z-y,U r z-U q y⟫ := by
  obtain ⟨v,a,ha,hv⟩ := h.prediction he hk q
  have hb := (norm_sub_le _ _).trans
    (add_le_add (hv r hs z hz h₂) (hv q (fun _ _ => rfl) y hy h₁))
  rw [show (U r z-v-a • (z-center q k)) - (U q y-v-a • (y-center q k)) =
    U r z-U q y-a • (z-y) by module] at hb
  have ht := (abs_real_inner_le_norm (z-y) _).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at ht
  linarith only [(abs_le.mp ht).1,mul_le_mul_of_nonneg_right ha.1 (sq_nonneg ‖z-y‖)]

theorem fields_ball (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∃ U : Route (closedBall (0:E) r) → E → E,
      Fields (closedBall 0 r) (logRule F C ε) n U ∧
      ∀ q y, y ∈ closedBall 0 r → U q y ∈ body F C y := by
  obtain ⟨C,hC,r,hr,h⟩ := log_extension (I := Unit) Bool hF hz hn hε (n+1)
  obtain ⟨V,hV⟩ := h (fun _ => 0) (fun _ => mem_closedBall_self hr.le)
  obtain ⟨U,hu,hv⟩ := build hV
  exact ⟨C,hC,r,hr,U,hu,fun q y hy => (hv q y hy).1.vertex (.inr ())⟩

end UniqueCFT.Rigidity.Velocity.Branch
end
