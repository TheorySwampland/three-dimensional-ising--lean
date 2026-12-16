module

public import UniqueCFT.Analysis.Rigidity.Profile.TailSum
public import UniqueCFT.Analysis.Rigidity.Profile.Outer
import Mathlib.Tactic.Positivity

/-! Removing a smooth exterior cutoff in lattice units. The tail
estimate uses only the large-distance bound, with no restriction
on how the observable is read inside the cutoff radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ζ : Vector → ℝ} {s c : ℝ}

theorem Cutoff.remove_sum (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (h : Cutoff ζ s) (hc : 0 < c) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (K S : ℝ) (F : Grid (Fin 3) → V), 0 ≤ K → 1 ≤ S →
      (∀ z, S < ‖realPoint z‖ → ‖F z‖ ≤ K / ‖realPoint z‖^(3+c)) →
      Summable F ∧ ‖(∑' z, ζ (S⁻¹ • realPoint z) • F z) - ∑' z, F z‖ ≤ J * K / S^c := by
  obtain ⟨J,hJ,hj⟩ := tail_sum ℝ hc
  obtain ⟨M,hM,hm⟩ := h.bounded
  refine ⟨J * (M+1),by positivity,?_⟩
  intro K S F hK hS ht
  have hp := zero_lt_one.trans_le hS
  let U := fun z => ζ (S⁻¹ • realPoint z) • F z
  have hi : Summable U := by
    refine summable_of_ne_finset_zero (s := Quadrature.active 1 (s*S)) fun z hz => ?_
    have hs (x) (hx : ζ (S⁻¹ • x) ≠ 0) : ‖x‖ ≤ s*S :=
      le_of_not_gt fun hv => hx (h.far hp hv)
    have he := grid_active (g := fun x => ζ (S⁻¹ • x)) (b := 2) le_rfl hs 0
      (z := z) (by rwa [pow_zero])
    have hx : site 2 0 z = realPoint z := by funext i; simp [site,realPoint]
    rw [hx] at he
    unfold U
    rw [he,zero_smul]
  have hz (z : Grid (Fin 3)) (hz : ‖realPoint z‖ ≤ S) : U z - F z = 0 := by
    unfold U
    rw [h.near hp hz,one_smul,sub_self]
  have hv (z : Grid (Fin 3)) (hz : S < ‖realPoint z‖) :
      ‖U z - F z‖ ≤ (M+1)*K / ‖realPoint z‖^(3+c) := by
    refine (norm_sub_le _ _).trans ?_
    unfold U
    rw [norm_smul,mul_div_assoc,add_mul,one_mul]
    have ht' := ht z hz
    exact add_le_add (mul_le_mul (hm _) ht' (norm_nonneg _) hM) ht'
  obtain ⟨h₁,h₂⟩ := hj ((M+1)*K) S (fun z => ‖U z - F z‖) (by positivity) hS
    (fun z h' => by rw [hz z h',norm_zero])
    (fun z h' => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hv z h')
  simp only [Real.norm_of_nonneg (norm_nonneg _)] at h₂
  have hF : Summable F := (hi.sub h₁.of_norm).congr fun z => sub_sub_cancel _ _
  have h₃ := (norm_tsum_le_tsum_norm h₁).trans h₂
  rw [hi.tsum_sub hF,←mul_assoc] at h₃
  exact ⟨hF,h₃⟩

end UniqueCFT.Rigidity.Profile
end
