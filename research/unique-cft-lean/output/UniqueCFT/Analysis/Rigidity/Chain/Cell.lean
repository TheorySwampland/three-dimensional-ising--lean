module

public import UniqueCFT.Analysis.Rigidity.Chain.Side
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The change in polygonal work over one small step is bounded
by the old charge. This uses only two triangles for each moving
side, even when successive sides have very different lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ} {σ : ℝ → ℝ} {n : ℕ} {p q : ℕ → E} {h C K : ℝ} {S : Set E} {ω : Form E}

def Triangles (S : Set E) (v : E → ℝ) (ω : Form E) (K : ℝ) (σ : ℝ → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ d : ℝ, ‖y-x‖ ≤ d → ‖z-x‖ ≤ d →
    |edge ω x y+edge ω y z+edge ω z x| ≤ K*(v x+σ d)*‖y-x‖*‖z-x‖

private theorem sum_triangles (x y z w : E) :
    edge ω x y-edge ω z w+(edge ω y w-edge ω x z) =
      (edge ω x y+edge ω y z+edge ω z x)+(edge ω w z+edge ω z y+edge ω y w) := by
  rw [edge_swap ω x z,edge_swap ω z w,edge_swap ω y z]
  ring

private theorem grow {r s t u D X Y : ℝ} (hk : 0 ≤ K) (hd : 0 ≤ D) (hu : 0 ≤ u)
    (hx : 0 ≤ X) (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : r ≤ X) (hy : s ≤ D) (hz : t ≤ Y) :
    K*(r+u)*s*t ≤ K*(X+u)*D*Y := by
  have hh := add_nonneg hx hu
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
    (add_le_add_left hr u) hk) hy hs (mul_nonneg hk hh)) hz ht
    (mul_nonneg (mul_nonneg hk hh) hd)

theorem Advance.cell (a : Advance S v C h n p q) (hh : 0 ≤ h)
    (hf : Fine C h n p) (hσ : Modulus σ) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (hv : ∀ x ∈ S, 0 ≤ v x) (hp : ∀ i ≤ n, p i ∈ S)
    (ht : Triangles S v ω K σ) {i : ℕ} (hi : i < n) :
    |edge ω (p i) (p (i+1))-edge ω (q i) (q (i+1))+
      (edge ω (p (i+1)) (q (i+1))-edge ω (p i) (q i))| ≤
      h*C*K*cost v σ (p i) (p (i+1)) := by
  have hd := a.shorter hh hi
  by_cases he : p (i+1) = p i
  · have he' : q (i+1) = q i := sub_eq_zero.mp (norm_le_zero_iff.mp
      (by simpa only [he,sub_self,norm_zero] using hd))
    simp [he,he',cost,edge_self]
  have hf' := hf i hi he
  rw [mul_add] at hf'
  obtain ⟨hz,_,_,h₁⟩ := a.1 i hi.le
  obtain ⟨hw,_,hw',h₂⟩ := a.1 (i+1) hi
  have hx := hp i hi.le
  have hy := hp (i+1) hi
  have hx' := hv _ hx
  have hy' := hv _ hy
  have h₃ := ht _ hx _ hy _ hz _ le_rfl (h₁.trans ((le_add_of_nonneg_right
    (by positivity : 0 ≤ h*C*‖p (i+1)‖)).trans hf'))
  have h₄ := ht _ hw _ hz _ hy ‖p (i+1)-p i‖ (by rw [norm_sub_rev]; exact hd)
    (by rw [norm_sub_rev]; exact h₂.trans ((le_add_of_nonneg_left
      (by positivity : 0 ≤ h*C*‖p i‖)).trans hf'))
  rw [norm_sub_rev (q i) (q (i+1)),norm_sub_rev (p (i+1)) (q (i+1))] at h₄
  have h₅ := grow hk (norm_nonneg _) (hσ.nonneg ‖p (i+1)-p i‖) (add_nonneg hx' hy')
    (norm_nonneg _) (norm_nonneg _)
    (le_add_of_nonneg_right hy' : v (p i) ≤ v (p i)+v (p (i+1)))
    (le_refl ‖p (i+1)-p i‖) h₁
  have h₆ := grow hk (norm_nonneg _) (hσ.nonneg ‖p (i+1)-p i‖) (add_nonneg hx' hy')
    (norm_nonneg _) (norm_nonneg _)
    (hw'.trans (le_add_of_nonneg_left hx')) hd h₂
  rw [sum_triangles]
  exact (abs_add_le _ _).trans ((add_le_add (h₃.trans h₅) (h₄.trans h₆)).trans_eq
    (by unfold cost; ring))

end UniqueCFT.Rigidity.Chain
end
