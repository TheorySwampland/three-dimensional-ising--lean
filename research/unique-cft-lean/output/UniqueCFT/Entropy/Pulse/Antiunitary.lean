module

public import UniqueCFT.Entropy.WordModular

/-! Conjugation covariance of the full conditional information.
At a finite trial the reflected tensor norm is the same double sum
with its two indices interchanged. This avoids choosing any basis
for a tensor product of antiunitary operators. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Conjugation

open MeasureTheory
open scoped TensorProduct ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q X Y : VonNeumannAlgebra H} {t : ℝ} (J : Conjugation H)

theorem image_join (P Q : VonNeumannAlgebra H) :
    J.image (join P Q) = join (J.image P) (J.image Q) := by
  refine le_antisymm ?_ (join_le.mpr
    ⟨J.image_mono (le_join_left _ _), J.image_mono (le_join_right _ _)⟩)
  have h : join P Q ≤ J.image (join (J.image P) (J.image Q)) := by
    apply join_le.mpr
    constructor
    · simpa only [image_twice] using J.image_mono (le_join_left (J.image P) (J.image Q))
    · simpa only [image_twice] using J.image_mono (le_join_right (J.image P) (J.image Q))
  simpa only [image_twice] using J.image_mono h

def trial (v : Trial X Y) : Trial (J.image X) (J.image Y) where
  n := v.n
  left i := J.push (v.left i)
  right i := J.push (v.right i)
  mem_left i := J.push_mem_image (v.mem_left i)
  mem_right i := J.push_mem_image (v.mem_right i)

theorem trial_joint (v : Trial X Y) (Ω : H) :
    (J.trial v).joint (J.act Ω) = J.act (v.joint Ω) := by
  simp only [Trial.joint, trial, push_apply, twice, map_sum]
  rfl

theorem trial_reference (v : Trial X Y) (Ω : H) :
    ‖(J.trial v).reference (J.act Ω)‖ ^ 2 = ‖v.reference Ω‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  simp only [Trial.reference, trial, ← push_star, push_apply, twice,
    sum_inner, inner_sum, TensorProduct.inner_tmul, inner_eq]
  rw [Finset.sum_comm]
  rfl

theorem trial_objective (v : Trial X Y) (Ω : H) (t : ℝ) :
    (J.trial v).objective (J.act Ω) t = v.objective Ω t := by
  rw [Trial.objective, trial_joint, trial_reference, J.act.norm_map, inner_eq, Trial.objective]
  rw [show (inner ℂ (v.joint Ω) Ω).re = (inner ℂ Ω (v.joint Ω)).re from
    inner_re_symm (𝕜 := ℂ) (v.joint Ω) Ω]

theorem le_resolvent (hΩ : ‖Ω‖ = 1) (X Y : VonNeumannAlgebra H) (ht : 0 < t) :
    resolvent Ω X Y t ≤ resolvent (J.act Ω) (J.image X) (J.image Y) t := by
  apply ciSup_le
  intro v
  rw [← J.trial_objective v]
  exact (J.trial v).le_resolvent (by rwa [J.act.norm_map]) ht

theorem resolvent_eq (hΩ : ‖Ω‖ = 1) (X Y : VonNeumannAlgebra H) (ht : 0 < t) :
    resolvent (J.act Ω) (J.image X) (J.image Y) t = resolvent Ω X Y t := by
  refine le_antisymm ?_ (J.le_resolvent hΩ X Y ht)
  simpa only [twice, image_twice] using J.le_resolvent
    (Ω := J.act Ω) (by rwa [J.act.norm_map]) (J.image X) (J.image Y) ht

theorem mutual_eq (hΩ : ‖Ω‖ = 1) (X Y : VonNeumannAlgebra H) :
    mutualInfo (J.act Ω) (J.image X) (J.image Y) = mutualInfo Ω X Y := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact congrArg (fun x => x - 1/(1+t)) (J.resolvent_eq hΩ X Y ht)

theorem le_charge (hΩ : ‖Ω‖ = 1) (P Q X : VonNeumannAlgebra H) :
    chargeAt Ω P Q X ≤ chargeAt (J.act Ω) (J.image P) (J.image Q) (J.image X) := by
  apply chargeAt_le
  intro A ha hA
  apply le_trans _ (change_le (J.factor ha) (J.image_mono hA) _ _ _)
  rw [change, change, J.mutual_eq hΩ, J.mutual_eq hΩ]

theorem charge_eq (hΩ : ‖Ω‖ = 1) (P Q X : VonNeumannAlgebra H) :
    chargeAt (J.act Ω) (J.image P) (J.image Q) (J.image X) = chargeAt Ω P Q X := by
  refine le_antisymm ?_ (J.le_charge hΩ P Q X)
  simpa only [twice, image_twice] using J.le_charge
    (Ω := J.act Ω) (by rwa [J.act.norm_map]) (J.image P) (J.image Q) (J.image X)

end UniqueCFT.Entropy.PulseWord.Algebra.Conjugation
end
