module

public import UniqueCFT.Analysis.Rigidity.Profile.RemoveSum
import Mathlib.Tactic.Positivity

/-! Passing between physical and grid units in the cutoff at
infinity. There is no regularity assumption on the grid reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι : Type*} [Fintype ι] {χ ζ : Vector → ℝ} {r s c : ℝ} {b : ℕ}

theorem Cutoff.outer_sum (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (hb : 2 ≤ b) (hc : 0 < c) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n (x : Config ι) (ε S L : ℝ) (G : Grid (Fin 3) → V),
      0 < ε → 0 ≤ L → 1 ≤ (b:ℝ)^n*S → ‖x‖ + r*ε ≤ S →
      (∀ z, (b:ℝ)^n*S < ‖realPoint z‖ → ‖G z‖ ≤ L / ‖realPoint z‖^(3+c)) →
      Summable (fun z => exterior χ x ε (site b n z) • G z) ∧
        ‖(∑' z, truncate χ ζ x ε S (site b n z) • G z) -
          ∑' z, exterior χ x ε (site b n z) • G z‖ ≤ D * L / ((b:ℝ)^n*S)^c := by
  obtain ⟨D,hD,hd⟩ := hζ.remove_sum V hc
  refine ⟨D,hD,fun n x ε S L G he hl hs hx hg => ?_⟩
  have hp := pow_pos (base_pos hb) n
  let F := fun z => exterior χ x ε (site b n z) • G z
  have ht (z : Grid (Fin 3)) (hz : (b:ℝ)^n*S < ‖realPoint z‖) :
      ‖F z‖ ≤ L / ‖realPoint z‖^(3+c) := by
    have hu := hz
    rw [realPoint_site hb n z,norm_smul_of_nonneg hp.le,mul_lt_mul_iff_right₀ hp] at hu
    unfold F
    rw [hχ.exterior_one he (hx.trans_lt hu),one_smul]
    exact hg z hz
  obtain ⟨hi,ha⟩ := hd L _ F hl hs ht
  refine ⟨hi,?_⟩
  have hu (z : Grid (Fin 3)) :
      truncate χ ζ x ε S (site b n z) • G z =
        ζ (((b:ℝ)^n*S)⁻¹ • realPoint z) • F z := by
    rw [realPoint_site hb n z,mul_inv_rev,←smul_smul,inv_smul_smul₀ hp.ne',
      truncate,mul_comm (exterior χ x ε _),mul_smul]
  simp_rw [hu]
  exact ha

end UniqueCFT.Rigidity.Profile
end
