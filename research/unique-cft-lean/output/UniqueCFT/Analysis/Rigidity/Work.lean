module

public import UniqueCFT.Analysis.Rigidity.Cone
import Mathlib.Tactic.Positivity

/-! A local circulation bound controls the difference of polygonal
integrals along the contracting paths. Only the first differences of
the paths and the values of the residual at their endpoints occur. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.ControlledCone

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v : E → ℝ} {ω : Form E} {K : ℝ} {x y : E}
    (q : ControlledCone S v)

theorem compare (hK : 0 ≤ K) (hv : ∀ x ∈ S, 0 ≤ v x)
    (hc : Circulation S v ω K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ x ∈ S, ∀ y ∈ S, ‖y-x‖ ≤ δ →
    ∀ᶠ n in atTop, |q.price ω n y - q.price ω n x - edge ω x y| ≤
      2*(K*(q.C*(v x+v y))+ε)*(q.C*‖y-x‖)*(q.C*(‖x‖+‖y‖)) := by
  obtain ⟨δ,hδ,ht⟩ := hc ε hε
  refine ⟨δ/q.C,div_pos hδ q.pos,?_⟩
  intro x hx y hy hd
  let L := q.C*(‖x‖+‖y‖)
  let B := q.C*‖y-x‖
  let A := K*(q.C*(v x+v y))+ε
  have hb : B ≤ δ := (le_div_iff₀' q.pos).mp hd
  have he : Tendsto (fun n : ℕ => L/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    tendsto_natCast_atTop_atTop
  filter_upwards [he.eventually_le_const hδ,eventually_gt_atTop 0] with n hn hn'
  have tri {a b c : E} (ha : a ∈ S) (hb' : b ∈ S) (hC : c ∈ S)
      (h₁ : v a ≤ q.C*(v x+v y)) (h₂ : ‖b-a‖ ≤ B) (h₃ : ‖c-a‖ ≤ L/n) :
      |edge ω a b + edge ω b c + edge ω c a| ≤ A*B*(L/n) := by
    have hA : 0 ≤ A := add_nonneg
      (mul_nonneg hK (mul_nonneg q.pos.le (add_nonneg (hv x hx) (hv y hy)))) hε.le
    exact (ht _ ha _ hb' _ hC (h₂.trans hb) (h₃.trans hn)).trans
      (mul_le_mul (mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_left h₁ hK) _)
        h₂ (norm_nonneg _) hA) h₃ (norm_nonneg _) (mul_nonneg hA ((norm_nonneg _).trans h₂)))
  have hf (z : E) (hz : z ∈ S) : q.sample n z n = z := by
    rw [sample,time_finish hn',q.finish z hz]
  have hz : q.sample n x 0 = q.sample n y 0 := by
    rw [sample,sample,time_start,q.start x hx,q.start y hy]
  have hu : |work ω (q.sample n y) n - work ω (q.sample n x) n -
      edge ω (q.sample n x n) (q.sample n y n)| ≤ 2*A*B*L := by
    apply strip_le hn' hz
    · intro i hi
      refine tri (q.mem hx hn' hi.le) (q.mem hy hn' hi.le) (q.mem hx hn' hi)
        ((q.value hx hn' hi.le).trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (hv y hy)) q.pos.le)) (q.side hy hx hn' hi.le) ?_
      exact (q.step hx hn' hi).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (norm_nonneg _)) q.pos.le) (Nat.cast_nonneg _))
    intro i hi
    refine tri (q.mem hy hn' hi) (q.mem hx hn' hi) (q.mem hy hn' hi.le)
      ((q.value hy hn' hi).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (hv x hx)) q.pos.le)) ?_ ?_
    · rw [norm_sub_rev]
      exact q.side hy hx hn' hi
    · rw [norm_sub_rev]
      exact (q.step hy hn' hi).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (norm_nonneg _)) q.pos.le) (Nat.cast_nonneg _))
  rw [hf x hx,hf y hy] at hu
  exact hu

end UniqueCFT.Rigidity.ControlledCone
end
