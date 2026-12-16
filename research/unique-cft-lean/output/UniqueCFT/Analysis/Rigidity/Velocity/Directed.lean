module

public import UniqueCFT.Analysis.Rigidity.Velocity.Project
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! When the convex set changes across an edge, only its support
in the direction of the current normal enters the estimate.
The two directional errors may compensate one another. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Body

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B D : Body E) {x y u v : E} {L M m δ e f : ℝ}

def Directed (u : E) (e : ℝ) : Prop :=
  ∀ z ∈ D.carrier, ⟪u-B.project u,z-B.project u⟫ ≤ e

def Gap (e : ℝ) : Prop := ∀ z ∈ D.carrier, ∃ p ∈ B.carrier, ‖z-p‖ ≤ e

theorem directed_self (u : E) : B.Directed B u 0 :=
  fun _ hz => B.normal u hz

theorem directed_of_gap (h : B.Gap D e) (u : E) :
    B.Directed D u (‖u-B.project u‖*e) := by
  intro z hz
  obtain ⟨p,hp,he⟩ := h z hz
  have hh := (real_inner_le_norm (u-B.project u) (z-p)).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  rw [show z-B.project u = z-p+(p-B.project u) from (sub_add_sub_cancel _ _ _).symm,
    inner_add_right]
  exact (add_le_of_nonpos_right (B.normal u hp)).trans hh

theorem projection_square (hb : B.Directed D u e) (hd : D.Directed B v f) :
    ‖D.project v-B.project u‖^2 ≤ ‖v-u‖*‖D.project v-B.project u‖ + (e+f) := by
  have h₁ := hb _ (D.mem v)
  have h₂ := hd _ (B.mem u)
  rw [← neg_sub (D.project v) (B.project u),inner_neg_right] at h₂
  have hh := real_inner_le_norm (v-u) (D.project v-B.project u)
  have he := real_inner_self_eq_norm_sq (D.project v-B.project u)
  simp only [inner_sub_left] at hh he h₁ h₂
  linarith only [hh,he,h₁,h₂]

private theorem solve {a b d g : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : a^2 ≤ b*a + g) (hg : g ≤ (b+d)*d) : a ≤ b+d := by
  by_contra! h'
  have hp := mul_pos (sub_pos.mpr h') (add_pos_of_pos_of_nonneg
    ((add_nonneg hb hd).trans_lt h') hd)
  linarith only [hp,h,hg]

theorem change (h : Increment L m x y u v) (hl : L ≤ M) (hδ : 0 ≤ δ)
    (hb : B.Directed D (u-M • x) e) (hd : D.Directed B (v-M • y) f)
    (he : e+f ≤ (M-m+δ)*δ*‖y-x‖^2) :
    Increment M (m-δ) x y (B.adjust M x u) (D.adjust M y v) := by
  have h₀ : ‖(v-M • y)-(u-M • x)‖ ≤ (M-m)*‖y-x‖ := by
    rw [sub_sub_sub_comm,← smul_sub]
    exact h.raise hl
  have he' := (B.projection_square D hb hd).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)) _)
  unfold Increment
  rw [adjust,adjust,add_sub_add_comm,← smul_sub,add_sub_cancel_left,
    show (M-(m-δ))*‖y-x‖ = (M-m)*‖y-x‖ + δ*‖y-x‖ by ring]
  exact solve (norm_nonneg _) ((norm_nonneg _).trans h₀) (mul_nonneg hδ (norm_nonneg _)) he'
    (he.trans_eq (by ring))

theorem change_of_gaps (h : Increment L m x y u v) (hl : L ≤ M) (hδ : 0 ≤ δ)
    (hb : B.Gap D e) (hd : D.Gap B f)
    (he : ‖B.adjust M x u-u‖*e + ‖D.adjust M y v-v‖*f ≤ (M-m+δ)*δ*‖y-x‖^2) :
    Increment M (m-δ) x y (B.adjust M x u) (D.adjust M y v) := by
  apply B.change D h hl hδ (B.directed_of_gap D hb _) (D.directed_of_gap B hd _)
  rwa [B.adjust_gap,D.adjust_gap,norm_sub_rev (B.project _),norm_sub_rev (D.project _)] at he

end UniqueCFT.Rigidity.Velocity.Body
end
