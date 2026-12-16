module

public import UniqueCFT.Conformal.CharacteristicDerivative

/-! Polarization of the characteristic Ward identity by differentiating
in one arbitrary compactly supported direction at a time. The intermediate
identity retains the source. Setting it to zero gives all even moments. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {Δ : ℝ} {μ : FieldLaw}

/-- The variation of an affine line of compact tests is the corresponding
affine line of varied tests. -/
theorem timeWardVariation_add_smul (Δ : ℝ) (u v : RealTest) (t : ℝ) (x : Point 2) :
    timeWardVariation Δ (u + t • v) x =
      timeWardVariation Δ u x + t * timeWardVariation Δ v x := by
  have hu := u.differentiable.differentiableAt (x := x)
  have hv := v.differentiable.differentiableAt (x := x)
  have hd : fderiv ℝ (⇑(u + t • v)) x =
      fderiv ℝ u x + t • fderiv ℝ v x := by
    change fderiv ℝ ((u : Point 2 → ℝ) + t • (v : Point 2 → ℝ)) x = _
    rw [fderiv_add hu (hv.const_smul t), fderiv_const_smul hv t]
  unfold timeWardVariation
  rw [hd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- At an arbitrary source the Ward identity includes the variation of
the source and one term for each varied insertion. No disjointness is used. -/
theorem CharacteristicTimeWard.weighted (h : CharacteristicTimeWard Δ μ)
    (hi : IntegrableFieldProducts μ) (n : ℕ)
    (f : Fin n → RealTest) (hf : ∀ i, HasCompactSupport (⇑(f i)))
    (g : Fin n → RealTest) (hg : ∀ i x, g i x = timeWardVariation Δ (f i) x)
    (u : RealTest) (hu : HasCompactSupport (⇑u)) (w : RealTest)
    (hw : ∀ x, w x = timeWardVariation Δ u x) :
    weightedCosine μ (n + 1) u (Fin.cons w f) +
      ∑ i, weightedCosine μ n u (Function.update f i (g i)) = 0 := by
  induction n generalizing u w with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, weightedCosine,
      cosineJet_succ, Nat.cast_zero, zero_mul, Fin.prod_univ_succ, Fin.cons_zero,
      Finset.prod_empty, mul_one, neg_mul, integral_neg, h u hu w hw, neg_zero]
  | succ n ih =>
    cases f using Fin.consCases with
    | cons v f =>
      cases g using Fin.consCases with
      | cons z g =>
        simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ] at hf hg
        have hsource (t : ℝ) : ∀ x, (w + t • z) x = timeWardVariation Δ (u + t • v) x := by
          intro x
          change w x + t * z x = _
          rw [hw, hg.1, timeWardVariation_add_smul]
        have hz (t : ℝ) := ih f hf.2 g hg.2 (u + t • v)
          (hu.add (hf.1.smul_left (f := fun _ => t))) (w + t • z) (hsource t)
        have hd := hasDerivAt_weightedCosine_cons hi (n + 1) u v w z f
        have hsum : HasDerivAt (fun t : ℝ => ∑ i,
            weightedCosine μ n (u + t • v) (Function.update f i (g i)))
            (∑ i, weightedCosine μ (n + 1) u (Fin.cons v (Function.update f i (g i)))) 0 :=
          HasDerivAt.fun_sum fun i _ =>
            hasDerivAt_weightedCosine hi n u v (Function.update f i (g i))
        have he := (hd.fun_add hsum).unique
          ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hz))
        rw [Fin.sum_univ_succ]
        simpa only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, Fin.cons_update,
          add_assoc] using he

/-- At zero source the varied source drops out. Every even phase factor is
nonzero, leaving the unweighted moment identity. -/
theorem CharacteristicTimeWard.even_moment (h : CharacteristicTimeWard Δ μ)
    (hi : IntegrableFieldProducts μ) {n : ℕ} (hn : Even n)
    (f : Fin n → RealTest) (hf : ∀ i, HasCompactSupport (⇑(f i)))
    (g : Fin n → RealTest) (hg : ∀ i x, g i x = timeWardVariation Δ (f i) x) :
    ∑ i, mixedMoment μ (Function.update f i (g i)) = 0 := by
  have hv : ∀ x, (0 : RealTest) x = timeWardVariation Δ 0 x := by
    intro x
    simp [timeWardVariation]
  have hw := h.weighted hi n f hf g hg 0 (by exact HasCompactSupport.zero) 0 hv
  have h0 : weightedCosine μ (n + 1) 0 (Fin.cons 0 f) = 0 := by
    simp only [weightedCosine, Fin.prod_univ_succ, Fin.cons_zero, map_zero, zero_mul,
      mul_zero, integral_zero]
  have he (F : Fin n → RealTest) : weightedCosine μ n 0 F = cosineJet n 0 * mixedMoment μ F := by
    simp only [weightedCosine, mixedMoment, map_zero, integral_const_mul]
  simp only [h0, zero_add, he, ← Finset.mul_sum] at hw
  exact (mul_eq_zero.mp hw).resolve_left (cosineJet_zero_of_even hn)

end UniqueCFT
end
