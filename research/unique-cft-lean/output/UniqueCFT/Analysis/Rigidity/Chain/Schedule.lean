module

public import UniqueCFT.Analysis.Rigidity.Chain.Drop
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Prescribed lower levels can be visited in order. For any finite
set of times the same distance estimate holds between every two of
them, since the cost of each descent is at most its height loss
multiplied by a fixed constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Drop

open Set Filter Metric
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] {W : E → ℝ} {r B : ℝ} {x : E}

def Visits (W : E → ℝ) (r B : ℝ) (x : E) (s : Finset ℝ) (p : ℝ → E) : Prop :=
  p 0 = x ∧ ∀ t ∈ insert 0 s, p t ∈ closedBall (0:E) r ∧ W (p t) = (1-t)*W x ∧
    ‖p t‖+B*W (p t) < r ∧ ∀ u ∈ insert 0 s, u ≤ t → ‖p t-p u‖ ≤ B*W x*(t-u)

variable [ProperSpace E] (h : Drop W r B)

include h in
theorem visits (hx : x ∈ closedBall (0:E) r) (hr : ‖x‖+B*W x < r)
    (s : Finset ℝ) (hs : ∀ t ∈ s, t ∈ Ioc (0:ℝ) 1) :
    ∃ p, Visits W r B x s p := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨fun _ => x,by simp [Visits,hx,hr]⟩
  | insert t s hst ih =>
    obtain ⟨p,h₀,hp⟩ := ih (fun u hu => hs u (Finset.mem_insert_of_mem hu))
    have ht := hs t (Finset.mem_insert_self t s)
    have hv (u) (hu : u ∈ insert 0 s) : u < t :=
      (Finset.mem_insert.mp hu).elim (fun e => e.symm ▸ ht.1) (hst u)
    let b := (insert 0 s).max' (Finset.insert_nonempty 0 s)
    have hb : b ∈ insert 0 s := Finset.max'_mem _ _
    have hle (u) (hu : u ∈ insert 0 s) : u ≤ b := Finset.le_max' _ u hu
    obtain ⟨hm,he,hb',hcost⟩ := hp b hb
    have hw := h.nonneg x hx
    have hlo : (1-t)*W x ≤ W (p b) := by
      rw [he]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left (hv b hb).le _) hw
    obtain ⟨z,hz,hwz,hstep,hroom⟩ := h.reach hm hb' (mul_nonneg (sub_nonneg.mpr ht.2) hw) hlo
    let q := Function.update p t z
    have old (u) (hu : u ∈ insert 0 s) : q u = p u := Function.update_of_ne (hv u hu).ne _ _
    have new : q t = z := Function.update_self _ _ _
    refine ⟨q,(old _ (Finset.mem_insert_self _ _)).trans h₀,?_⟩
    rw [Finset.insert_comm]
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · rw [new]
      refine ⟨hz,hwz,hroom,?_⟩
      intro v hv' _
      rcases Finset.mem_insert.mp hv' with rfl|hv'
      · simp [new]
      rw [old v hv']
      exact (norm_sub_le_norm_sub_add_norm_sub z (p b) (p v)).trans
        (by linarith only [hstep,hcost v hv' (hle v hv'),congrArg (B * ·) he])
    obtain ⟨hu₁,hu₂,hu₃,hu₄⟩ := hp u hu
    rw [old u hu]
    refine ⟨hu₁,hu₂,hu₃,?_⟩
    intro v hv' hvu
    have hv'' := (Finset.mem_insert.mp hv').resolve_left
      (fun hvt => (hv u hu).not_ge (hvt ▸ hvu))
    rw [old v hv'']
    exact hu₄ v hv'' hvu

end UniqueCFT.Rigidity.Chain.Drop
end
