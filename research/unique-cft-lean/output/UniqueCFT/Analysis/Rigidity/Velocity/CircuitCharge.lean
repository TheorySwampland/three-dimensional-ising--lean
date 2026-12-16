module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitRecenter
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reassign a controlled fraction of the steep packets to the
unassigned packet. The resulting unassigned net charge is bounded
by the vertical projection of the total charge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι E Y J : Type*} [Fintype ι] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : E →ₗ[ℝ] Y} {L : E →ₗ[ℝ] ℝ} {K : ℝ}


def Ready (P : E →ₗ[ℝ] Y) (L : E →ₗ[ℝ] ℝ) (K : ℝ)
    (d : ℕ → ℝ) (n : ℕ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ)
    (a b : ℕ) (D : ℝ) : Prop :=
  ∃ r, Packed P L K d n z v w a b r D ∧
    ‖P (net v r)‖ ≤ 2*‖P (net v w)‖ ∧ ‖net v r‖ ≤ (2*K+2)*‖P (net v w)‖

variable {d : ℕ → ℝ} {n a b : ℕ} {z : ι → ℕ} {v : ι → E}
    {w r : ι → ℝ} {D : ℝ}

theorem Ready.mono (h : Ready P L K d n z v w a b D) {C : ℝ} (hc : D ≤ C) :
    Ready P L K d n z v w a b C := by
  obtain ⟨r,hr,hg⟩ := h
  exact ⟨r,hr.mono le_rfl hc,hg⟩

theorem Packed.charge (H : Packed P L (16*K) d n z v w a b r D)
    (h : ∀ x, ‖x‖ ≤ ‖P x‖ + |L x|) (hK : 1 ≤ K)
    (hd : ∀ k, 0 ≤ d k) (hab : a ≤ b) (hb : b ≤ n) :
    Ready P L K d n z v w a b (D+span d a b*(8*K*‖P (net v r)‖)) := by
  have hk : K ≤ 16*K := by linarith only [hK]
  have h₀ := span_nonneg (fun k _ => hd k) hb a
  have hp := zero_lt_one.trans_le hK
  obtain ⟨hr,J,hJ,u,t,hu,he,ht,hg,hc⟩ := H
  rcases reserve h hK (net v r) (fun j => net v (u j)) hg with h'|⟨s,hs,hi,hb'⟩
  · refine ⟨r,⟨hr,J,hJ,u,t,hu,he,ht,fun j => (hg j).weaken hk,
        hc.trans (le_add_of_nonneg_right (by positivity))⟩,?_⟩
    rw [he,net_add,net_sum]
    exact h'
  let u' : Option J → ι → ℝ := fun j =>
    j.elim (r+combine u s) (fun k => (1-s k) • u k)
  let t' : Option J → ℕ := fun j => j.elim b t
  refine ⟨0,⟨fun _ => le_refl _,Option J,inferInstance,u',t',?_,?_,?_,?_,?_⟩,?_⟩
  · rintro (_|j) i
    · exact add_nonneg (hr i) (combine_nonneg hu (fun j => (hs j).1) i)
    exact mul_nonneg (sub_nonneg.mpr (hs j).2) (hu j i)
  · rw [zero_add,Fintype.sum_option]
    exact he.trans (recenter_sum u r s).symm
  · rintro (_|j)
    · exact mem_Icc.mpr ⟨hab,le_rfl⟩
    exact ht j
  · rintro (_|j)
    · change steep _ _ _ (net v (r+combine u s))
      rw [net_add,net_combine]
      exact hi
    change steep _ _ _ (net v ((1-s j) • u j))
    rw [net_smul]
    exact ((hg j).weaken hk).smul _
  · rw [move_zero,zero_add,Fintype.sum_option]
    exact (recenter hd hab hb z v r u ht hs).trans
      (add_le_add hc (mul_le_mul_of_nonneg_left hb' h₀))
  simp only [net_zero,map_zero,norm_zero]
  exact ⟨by positivity,by positivity⟩

end UniqueCFT.Rigidity.Velocity.Circuit
end
