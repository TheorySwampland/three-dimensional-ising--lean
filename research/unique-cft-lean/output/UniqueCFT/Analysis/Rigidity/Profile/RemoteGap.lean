module

public import UniqueCFT.Analysis.Rigidity.Profile.Short.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Appending one distant point to a compact family preserves a
uniform positive gap throughout the interpolation stencil. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {S : Set (Config ι)}

theorem remote_gap (hS : IsCompact S) (hδ : S ⊆ (separation ι).region) :
    ∃ a R : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ R ∧ ∀ x ∈ S, ∀ z : Vector, R ≤ ‖z‖ →
      ∀ y : Config (Option ι), dist y (extend x z) ≤ a/2 →
        a ≤ (separation (Option ι)).val y ∧ size y ≤ 3*‖z‖ := by
  obtain ⟨r,A,hr,hA,h⟩ := Short.configuration_window hS hδ
  let a := min r 1
  have ha : a ≤ 1 := min_le_right _ _
  refine ⟨a,A+2,lt_min hr zero_lt_one,ha,by linarith only [hA],fun x hx z hz y hy => ?_⟩
  obtain ⟨hu,hv⟩ := h x hx x ((dist_self x).trans_le hr.le)
  have hx' : ‖x‖ ≤ A := by unfold size at hu; linarith only [hu]
  have he : 2*a ≤ (separation (Option ι)).val (extend x z) := by
    refine separation_extend_iff.mpr ⟨le_trans ?_ hv,fun i => ?_⟩
    · exact mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two
    rw [dist_eq_norm]
    linarith only [ha,hz,hx',norm_le_norm_sub_add z (place x i),place_norm_le x i]
  have hh := (separation_stable (Option ι)).2 (extend x z) y
  rw [dist_comm] at hh
  refine ⟨by linarith only [he,hy,hh],?_⟩
  have hu' := norm_le_norm_sub_add y (extend x z)
  rw [extend_norm,max_eq_right (by linarith only [hx',hz]),← dist_eq_norm] at hu'
  unfold size
  linarith only [hu',hy,hz,ha,hA]

theorem remote_grid {a : ℝ} {b : ℕ} (hb : 2 ≤ b) (n : ℕ) (ha : 0 < a)
    (hn : 1 / a^2 ≤ (b:ℝ)^n) (u : Grid (Option ι × Fin 3))
    (hg : a ≤ (separation (Option ι)).val (site b n u)) :
    (b:ℝ)^n ≤ ((separation (Option ι)).val (realPoint u))^2 := by
  have hp := pow_pos (base_pos hb) n
  rw [realPoint_site hb n u,(separation (Option ι)).scale _ hp,mul_pow,sq ((b:ℝ)^n),mul_assoc]
  exact le_mul_of_one_le_right hp.le (((div_le_iff₀ (pow_pos ha 2)).mp hn).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hg 2) hp.le))

end UniqueCFT.Rigidity.Profile
end
