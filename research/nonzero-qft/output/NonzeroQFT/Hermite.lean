module

public import NonzeroQFT.NuclearRealization
import SchwartzNuclear.HermiteTensorProduct

/-! Hermite expansions and coefficient bounds for the three-dimensional real Schwartz space. -/

public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open GaussianField MeasureTheory

private def schwartzExpansion : RealTest ≃L[ℝ] RapidDecaySeq :=
  (schwartzDomCongr (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ))).trans
    (schwartzRapidDecayEquivNd 2)

@[instance_reducible] private def schwartzBasisData : DyninMityaginSpace RealTest :=
  DyninMityaginSpace.ofRapidDecayEquiv
    (fun kl : ℕ × ℕ => SchwartzMap.seminorm ℝ kl.1 kl.2)
    (schwartz_withSeminorms ℝ _ ℝ) schwartzExpansion

/-- The real Schwartz Hermite basis, indexed by natural numbers. -/
def hermiteBasis (n : ℕ) : RealTest := schwartzBasisData.basis n

/-- The continuous linear coefficient of a Hermite basis vector. -/
def hermiteCoeff (n : ℕ) : TemperedField := schwartzBasisData.coeff n

/-- The Hermite series converges in the topology of the Schwartz test space. -/
theorem hermiteExpansion (f : RealTest) :
    HasSum (fun n => hermiteCoeff n f • hermiteBasis n) f := by
  change HasSum (fun n => (schwartzExpansion f).val n •
    schwartzExpansion.symm (RapidDecaySeq.basisVec n)) f
  simpa only [ContinuousLinearEquiv.coe_coe, map_smul,
    ContinuousLinearEquiv.symm_apply_apply] using
    (RapidDecaySeq.hasSum_basisVec (schwartzExpansion f)).mapL
      schwartzExpansion.symm.toContinuousLinearMap

/-- Every continuous Schwartz seminorm of the basis grows at most polynomially. -/
theorem hermiteBasis_growth (p : Seminorm ℝ RealTest) (hp : Continuous p) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ n, p (hermiteBasis n) ≤ C * (1 + (n : ℝ)) ^ d := by
  classical
  obtain ⟨s, c, hc, hcp⟩ := Seminorm.bound_of_continuous schwartzBasisData.h_with p hp
  obtain ⟨D, hD, d, hgrowth⟩ := finset_sup_poly_bound schwartzBasisData.p s hermiteBasis
    (fun i _ => schwartzBasisData.basis_growth i)
  refine ⟨(c : ℝ) * D, d, mul_pos (by exact_mod_cast (pos_of_ne_zero hc)) hD, fun n => ?_⟩
  calc
    p (hermiteBasis n) ≤ (c • s.sup schwartzBasisData.p) (hermiteBasis n) :=
      hcp (hermiteBasis n)
    _ = (c : ℝ) * (s.sup schwartzBasisData.p) (hermiteBasis n) := rfl
    _ ≤ (c : ℝ) * (D * (1 + (n : ℝ)) ^ d) :=
      mul_le_mul_of_nonneg_left (hgrowth n) c.coe_nonneg
    _ = (c : ℝ) * D * (1 + (n : ℝ)) ^ d := (mul_assoc _ _ _).symm

/-- Multiplying Hermite coefficients by any polynomial weight still leaves a summable bound
controlled by a single continuous Schwartz seminorm. -/
theorem hermiteCoeff_decay (d : ℕ) :
    ∃ (w : ℕ → ℝ) (p : Seminorm ℝ RealTest), Summable w ∧ Continuous p ∧
      (∀ n, 0 ≤ w n) ∧ ∀ (n : ℕ) f, ‖(1 + (n : ℝ)) ^ d * hermiteCoeff n f‖ ≤ w n * p f := by
  classical
  obtain ⟨C, hC, s, hdecay⟩ := schwartzBasisData.coeff_decay (d + 2)
  let q := s.sup schwartzBasisData.p
  have hq : Continuous q := by
    exact Finset.sup_induction (p := fun p : Seminorm ℝ RealTest => Continuous p)
      (show Continuous (⊥ : Seminorm ℝ RealTest) from continuous_const)
      (fun _ hp _ hp' => hp.sup hp')
      (fun i _ => schwartzBasisData.h_with.continuous_seminorm i)
  have hw : Summable fun n : ℕ => 1 / (1 + (n : ℝ)) ^ 2 := by
    apply ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
      Nat.succ_injective).congr
    intro n
    simp [Nat.cast_succ, add_comm]
  refine ⟨fun n => C * (1 / (1 + (n : ℝ)) ^ 2), q, hw.mul_left C, hq, fun n => by positivity,
    fun n f => ?_⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 + (n : ℝ)) ^ d)]
  have hh : |hermiteCoeff n f| * (1 + (n : ℝ)) ^ (d + 2) ≤ C * q f := hdecay f n
  have hn : (0 : ℝ) < (1 + (n : ℝ)) ^ 2 := by positivity
  rw [show C * (1 / (1 + (n : ℝ)) ^ 2) * q f =
    C * q f / (1 + (n : ℝ)) ^ 2 by ring]
  apply (le_div_iff₀ hn).2
  rwa [mul_comm ((1 + (n : ℝ)) ^ d), mul_assoc, ← pow_add]

/-- A uniform covariance bound by a continuous Schwartz seminorm realizes the laws in a
metric carrier with compact energy sublevels. -/
theorem cutoffRealizationOfHermiteCovariance (laws : ℕ → FieldLaw)
    (p : Seminorm ℝ RealTest) (hp : Continuous p) (A : ℝ) (hA : 0 ≤ A)
    (hint : ∀ j (f : RealTest),
      Integrable (fun u : TemperedField => (u f) ^ 2) (laws j).toMeasure)
    (hcov : ∀ j (f : RealTest), (∫ u : TemperedField, (u f) ^ 2 ∂(laws j).toMeasure) ≤
      A * (p f) ^ 2) : Nonempty (CutoffRealization laws) := by
  apply cutoffRealizationOfSeminormEstimate laws hermiteBasis hermiteCoeff hermiteExpansion
    (fun d => ?_) hermiteBasis_growth p hp A hA (fun j n => hint j (hermiteBasis n)) hcov
  exact hermiteCoeff_decay d

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
