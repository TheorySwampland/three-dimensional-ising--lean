module

public import UniqueCFT.Analysis.Rigidity.Profile.TailIntegral
public import UniqueCFT.Analysis.Rigidity.Profile.Outer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Removing the outer cutoff with a uniform error. The estimate
is independent of the inner weight once all its holes fit inside
the region on which the outer cutoff equals one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open MeasureTheory

variable {χ ζ : Vector → ℝ} {r s c : ℝ}

theorem Cutoff.remove (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (h : Cutoff ζ s) (hc : 0 < c) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (K S : ℝ) (F : Vector → V), 0 ≤ K → 0 < S → Continuous F →
      (∀ z, S < ‖z‖ → ‖F z‖ ≤ K / ‖z‖^(3+c)) →
      Integrable F ∧ ‖(∫ z, ζ (S⁻¹ • z) • F z) - ∫ z, F z‖ ≤ J * K / S^c := by
  obtain ⟨J,hJ,hj⟩ := tail_integral V hc
  obtain ⟨M,hM,hm⟩ := h.bounded
  refine ⟨J * (M+1),by positivity,?_⟩
  intro K S F hK hS hf ht
  let U := fun z => ζ (S⁻¹ • z) • F z
  have hi : Integrable U := h.compact_weight hf hS
  have hu : Continuous U := (h.smooth.continuous.comp
    (show Continuous (fun z : Vector => S⁻¹ • z) by fun_prop)).smul hf
  have hz (z : Vector) (hz : ‖z‖ ≤ S) : U z - F z = 0 := by
    unfold U
    rw [h.near hS hz,one_smul,sub_self]
  have hv (z : Vector) (hz : S < ‖z‖) : ‖U z - F z‖ ≤ (M+1)*K / ‖z‖^(3+c) := by
    refine (norm_sub_le _ _).trans ?_
    unfold U
    rw [norm_smul,mul_div_assoc,add_mul,one_mul]
    have ht' := ht z hz
    exact add_le_add (mul_le_mul (hm _) ht' (norm_nonneg _) hM) ht'
  obtain ⟨h₁,h₂⟩ := hj ((M+1)*K) S _ (by positivity) hS (hu.sub hf) hz hv
  have hF : Integrable F := (hi.sub h₁).congr (.of_forall fun z => sub_sub_cancel _ _)
  simp only [Pi.sub_apply] at h₂
  rw [integral_sub hi hF,←mul_assoc] at h₂
  exact ⟨hF,h₂⟩

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {b : ℕ}
    {C : V ≃L[ℝ] V} {f : Grid (Option ι × Fin 3) → V}

theorem Scheme.remove (h : Scheme b (separation (Option ι)) C f)
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (hc : 0 < c) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (x : Config ι) (ε S K : ℝ), 0 < ε → 0 < S → 0 ≤ K →
      ‖x‖ + r*ε ≤ S → (r+1)*ε ≤ (separation ι).val x →
      (∀ z, S < ‖z‖ → ‖kernel b C f (extend x z)‖ ≤ K / ‖z‖^(3+c)) →
      Integrable (fun z => exterior χ x ε z • kernel b C f (extend x z)) ∧
      ‖(∫ z, truncate χ ζ x ε S z • kernel b C f (extend x z)) -
        ∫ z, exterior χ x ε z • kernel b C f (extend x z)‖ ≤ J * K / S^c := by
  obtain ⟨J,hJ,hj⟩ := hζ.remove V hc
  refine ⟨J,hJ,fun x ε S K he hs hk hv hx ht => ?_⟩
  have hu (z : Vector) (hz : S < ‖z‖) :
      ‖exterior χ x ε z • kernel b C f (extend x z)‖ ≤ K / ‖z‖^(3+c) := by
    rw [hχ.exterior_one he (hv.trans_lt hz),one_smul]
    exact ht z hz
  obtain ⟨hi,ha⟩ := hj K S _ hk hs (h.exterior_continuous hχ he hx) hu
  refine ⟨hi,?_⟩
  simp only [truncate,mul_comm (exterior χ x ε _),mul_smul]
  exact ha

end UniqueCFT.Rigidity.Profile
end
