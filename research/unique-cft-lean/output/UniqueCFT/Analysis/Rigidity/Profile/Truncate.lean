module

public import UniqueCFT.Analysis.Rigidity.Profile.CutoffBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single pure-derivative bound for both the moving collision
cutoffs and the cutoff at the remote end. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Cutoff

open scoped ContDiff

variable {χ ζ : Vector → ℝ} {r s : ℝ}

theorem exterior_bound (h : Cutoff χ r) (ι : Type*) [Fintype ι] :
    ∃ B : ℕ → ℝ, ∀ (p : ℕ) (i : Fin 3) (x : Config ι) (z : Vector) (ε : ℝ),
      0 < ε →
      ‖iteratedDeriv p (fun t : ℝ => exterior χ x ε (z+t • Pi.single i 1)) 0‖ ≤ B p / ε^p := by
  obtain ⟨D,_,hD⟩ := h.scaled_bound
  refine ⟨fun p => 1 + Fintype.card ι * D p,?_⟩
  intro p i x z ε he
  let F := fun j : ι => fun t : ℝ => χ (ε⁻¹ • (z+t • Pi.single i 1-place x j))
  have hf (j : ι) (_ : j ∈ Finset.univ) : ContDiffAt ℝ p (F j) 0 := by
    refine ((h.smooth.of_le (by simp)).comp ?_).contDiffAt
    fun_prop
  have hu : ‖iteratedDeriv p (fun _ : ℝ => (1:ℝ)) 0‖ ≤ 1 / ε^p := by
    rw [iteratedDeriv_const]
    by_cases hp : p = 0
    · simp [hp]
    rw [ite_eq_right hp,norm_zero]
    positivity
  change ‖iteratedDeriv p ((fun _ : ℝ => (1:ℝ)) - (fun t => ∑ j, F j t)) 0‖ ≤ _
  rw [iteratedDeriv_sub contDiffAt_const (ContDiffAt.sum hf),iteratedDeriv_fun_sum hf,add_div]
  refine (norm_sub_le _ _).trans (add_le_add hu ((norm_sum_le _ _).trans ?_))
  refine (Finset.sum_le_sum fun j _ => hD p i z (place x j) ε he).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_assoc]

theorem truncate_bound (h : Cutoff χ r) (k : Cutoff ζ s) (ι : Type*) [Fintype ι] :
    ∃ B : ℕ → ℝ, ∀ (p : ℕ) (i : Fin 3) (x : Config ι) (z : Vector) (ε S : ℝ),
      0 < ε → ε ≤ S →
      ‖iteratedDeriv p (fun t : ℝ => truncate χ ζ x ε S (z+t • Pi.single i 1)) 0‖
        ≤ B p / ε^p := by
  obtain ⟨B,hB⟩ := h.exterior_bound ι
  obtain ⟨D,hd,hD⟩ := k.scaled_bound
  refine ⟨Quadrature.productCost B D,fun p i x z ε S he hs => ?_⟩
  have hl : ContDiff ℝ ∞ (fun t : ℝ => z+t • Pi.single i 1) := by fun_prop
  have hk : ContDiff ℝ ∞ (fun t : ℝ => ζ (S⁻¹ • (z+t • Pi.single i 1))) :=
    k.smooth.comp (by fun_prop)
  have ht (q : ℕ) : ‖iteratedDeriv q (fun t : ℝ => ζ (S⁻¹ • (z+t • Pi.single i 1))) 0‖ ≤
      D q * 1 / ε^q := by
    have hu := hD q i z 0 S (he.trans_le hs)
    simp only [sub_zero] at hu
    rw [mul_one]
    exact hu.trans (div_le_div_of_nonneg_left (hd q) (pow_pos he q) (pow_le_pow_left₀ he.le hs q))
  simpa only [mul_one] using! Quadrature.product_bound he zero_le_one
    ((h.smooth_exterior x ε).comp hl).contDiffAt hk.contDiffAt
    (fun q => hB q i x z ε he) ht p

end UniqueCFT.Rigidity.Profile.Cutoff
end
