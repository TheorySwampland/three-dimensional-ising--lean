module

public import UniqueCFT.Lattice.PlanePinBridge
import NonzeroQFT.SelectionSymmetry
import NonzeroQFT.SelectionGibbs
import Mathlib.Tactic.Linarith

/-! Finite energy for the original free-boundary box. Two configurations
that agree off a fixed patch have comparable weights, uniformly in the
volume. Only bonds incident to the patch can contribute to the cost. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTModel.Ising3D

variable {n : ℕ}

/-- Initial vertices of all positively oriented bonds meeting a patch. -/
def incidentOrigins (A : Finset Site) : Finset Site :=
  A ∪ Finset.univ.biUnion (fun j : Fin 3 => A.image (fun x => x - Pi.single j 1))

private def localTerm (σ : BoxConfig n) (x : Site) : ℝ :=
  localSpin .free σ x * ∑ i : Fin 3, localSpin .free σ (x + Pi.single i 1)

private theorem abs_localSpin (σ : BoxConfig n) (x : Site) :
    |localSpin .free σ x| ≤ 1 := by
  by_cases h : x ∈ box n
  · cases he : σ ⟨x, h⟩ <;> simp [localSpin, h, he]
  · simp [localSpin, h]

private theorem abs_localTerm (σ : BoxConfig n) (x : Site) : |localTerm σ x| ≤ 3 := by
  rw [localTerm, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (abs_localSpin σ x)).trans ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_card_nsmul _ _ (1 : ℝ) (fun i _ => abs_localSpin σ _)).trans
    (by norm_num)

private theorem localTerm_eq {σ τ : BoxConfig n} {A : Finset Site}
    (h : ∀ i : ↥(box n), i.val ∉ A → σ i = τ i) {x : Site}
    (hx : x ∉ incidentOrigins A) : localTerm σ x = localTerm τ x := by
  have hs (z : Site) (hz : z ∉ A) : localSpin .free σ z = localSpin .free τ z := by
    by_cases hi : z ∈ box n
    · simp [localSpin, hi, h ⟨z, hi⟩ hz]
    · simp [localSpin, hi]
  have hx' : x ∉ A := fun h => hx (Finset.mem_union_left _ h)
  rw [localTerm, localTerm, hs x hx']
  refine congrArg (localSpin .free τ x * ·) (Finset.sum_congr rfl fun i _ => hs _ ?_)
  intro hi
  exact hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨_, hi, add_sub_cancel_right _ _⟩⟩))

private theorem energy_difference_le {σ τ : BoxConfig n} {A : Finset Site}
    (h : ∀ i : ↥(box n), i.val ∉ A → σ i = τ i) :
    (∑ i : ↥(box n), localTerm σ i.val) - (∑ i : ↥(box n), localTerm τ i.val) ≤
      (incidentOrigins A).card * (6 : ℝ) := by
  let K := Finset.univ.filter (fun i : ↥(box n) => i.val ∈ incidentOrigins A)
  have hK : K.card ≤ (incidentOrigins A).card :=
    Finset.card_le_card_of_injOn Subtype.val
      (fun _ hi => (Finset.mem_filter.mp hi).2) Subtype.val_injective.injOn
  rw [← Finset.sum_sub_distrib,
    ← Finset.sum_filter_of_ne (p := fun i : ↥(box n) => i.val ∈ incidentOrigins A) (by
      intro i _ hi
      exact of_not_not fun hn => hi (sub_eq_zero.mpr (localTerm_eq h hn)))]
  have he (i : ↥(box n)) : localTerm σ i.val - localTerm τ i.val ≤ 6 := by
    apply (le_abs_self _).trans
    exact (abs_sub _ _).trans ((add_le_add (abs_localTerm σ _) (abs_localTerm τ _)).trans
      (by norm_num))
  refine (Finset.sum_le_card_nsmul K _ 6 (fun i _ => he i)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by norm_num)

theorem freeBoxWeight_le_of_eq_outside {σ τ : BoxConfig n} {A : Finset Site}
    (h : ∀ i : ↥(box n), i.val ∉ A → σ i = τ i) :
    weight criticalBeta .free σ ≤
      Real.exp (criticalBeta * ((incidentOrigins A).card * 6)) * weight criticalBeta .free τ := by
  have he (ω : BoxConfig n) : weight criticalBeta .free ω =
      Real.exp (criticalBeta * ∑ i : ↥(box n), localTerm ω i.val) :=
    ConstructiveQFT.Model.Ising3D.ScalingLimit.weight_eq_exp_freeEnergyForward _ _
  rw [he, he, ← Real.exp_add, Real.exp_le_exp, ← mul_add]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (energy_difference_le h))
    ConstructiveQFT.Model.Ising3D.ScalingLimit.criticalBeta_nonneg

end UniqueCFT
end
