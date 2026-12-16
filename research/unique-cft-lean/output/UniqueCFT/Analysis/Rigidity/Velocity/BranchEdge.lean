module

public import UniqueCFT.Analysis.Rigidity.Velocity.BranchReference
public import UniqueCFT.Analysis.Rigidity.Velocity.MildUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A shared site at one endpoint gives the exact edge inequality.
Otherwise use the radius of any common earlier ball. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Branch

open Set Metric Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {n k : ℕ} {F : E → ℝ} {C ε : ℝ}
    {U : Route S → E → E} {q r : Route S} {y z : E}

def Charge (q r : Route S) (m : ℕ) (y z : E) (d : ℝ) : Prop :=
  ∃ k < m, Common q r k ∧
    (((y = center q k ∨ z = center q k) ∧ 0 ≤ d) ∨
      (‖y-center q k‖ ≤ radius q k ∧ ‖z-center q k‖ ≤ radius q k ∧ radius q k ≤ d))

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem coincident {w v : E} (h : link C y y w v) : v = w := by
  have ht : ‖v-w‖ ≤ 0 := by simpa only [sub_self,norm_zero,mul_zero] using h.2
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ht (norm_nonneg _)))

theorem Fields.exact (h : Fields S (logRule F C ε) n U)
    (hk : k < n) (hs : Common q r k) (hy : y ∈ S) (hz : z ∈ S)
    (he : y = center q k ∨ z = center q k) : link C y z (U q y) (U r z) := by
  obtain ⟨W,hW⟩ := h k hk q
  have hl : link C (center q k) y (W false) (U q y) :=
    (hW q (fun _ _ => rfl) y hy).1.pair (.inl false) (.inr ())
  have hr : link C (center q k) z (W false) (U r z) :=
    (hW r hs z hz).1.pair (.inl false) (.inr ())
  rcases he with rfl|rfl
  · rwa [coincident hl]
  rw [coincident hr]
  exact hl.symm

theorem Fields.charged {d : ℝ} (h : Fields S (logRule F C ε) n U)
    (he : 0 ≤ ε) (hy : y ∈ S) (hz : z ∈ S) (hc : Charge q r n y z d) :
    ‖z-y‖^2 - 4*ε*d*‖z-y‖ ≤ ⟪z-y,U r z-U q y⟫ := by
  obtain ⟨k,hk,hs,⟨hf,hd⟩|⟨h₁,h₂,hd⟩⟩ := hc
  · exact (sub_le_self _ (mul_nonneg (mul_nonneg (by linarith only [he]) hd)
      (norm_nonneg _))).trans (h.exact hk hs hy hz hf).1
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (by linarith only [he] : 0 ≤ 4*ε)) (norm_nonneg _)) _).trans (h.edge he hk hs hy hz h₁ h₂)

end UniqueCFT.Rigidity.Velocity.Branch
end
