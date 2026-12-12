module

public import ConstructiveQFT.Model.Ising3D.VarianceNormalizedSubsequentialLimit.Definition
public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.ContinuumField
import NonzeroQFT.MirrorField
import NonzeroQFT.SelectionWitness

/-! Time reflection for all smeared polynomials and the one-field OS witness. -/

@[expose] public section
noncomputable section
namespace AtlasTangent

open ConstructiveQFT.OsterwalderSchraderAxiom ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory

/-- The degree can vary with the summand. Integrability uses the mixed moment
of the concatenated pair of test families, even for overlapping supports. -/
theorem polynomialReflectionPositive {ν : CriticalState} {p : NormalizationProbe}
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : ∀ j, 0 < a j)
    (hm : ProbeMomentsConverge ν.val p a μ) :
    ConstructiveQFT.Model.Ising3D.PolynomialReflectionPositive μ := by
  intro k n c f g hf hg
  constructor
  · simp_rw [Fintype.sum_mul_sum]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    have h := (Complex.ofRealCLM.integrable_comp (hm _ (Fin.append (g i) (f j))).1).const_mul
      (starRingEnd ℂ (c i) * c j)
    apply h.congr
    filter_upwards with ω
    rw [mul_mul_mul_comm (starRingEnd ℂ (c i)) _ (c j)]
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Complex.ofRealCLM_apply,
      Complex.ofReal_mul, Complex.ofReal_prod]
  · have hzero (i : Fin k) (j : Fin (n i)) (x : Point 2) (hx : x 0 ≤ 0) : f i j x = 0 :=
      Function.notMem_support.mp fun h => (hf i j x (subset_tsupport _ h)).not_ge hx
    have hpos := ((coordinateFieldMirror 0).tangent_polynomialPositivity ν.property ha hm
      c f g hzero (fun i j x =>
      (hg i j x).trans (reflectTest_apply (f i j) x).symm)).2
    simpa only [mirrorPolynomialPair, mirrorPolynomialEval, Complex.star_def, map_sum, map_mul,
      Complex.conj_ofReal, Complex.ofReal_prod, map_prod] using hpos

/-- If the supports are disjoint, every derivative of their tensor vanishes at
collisions because the entire closed support avoids the diagonal. -/
theorem vanishesOnDiagonal_of_disjoint {f g : RealTest} {t : Test 2 2}
    (hd : Disjoint (tsupport (f : Point 2 → ℝ)) (tsupport (g : Point 2 → ℝ)))
    (ht : ∀ x, t x = ((f (x 0) * g (x 1) : ℝ) : ℂ)) :
    VanishesOnDiagonal t := by
  have hs : tsupport (t : Config 2 2 → ℂ) ⊆
      {x | x 0 ∈ tsupport (f : Point 2 → ℝ)} ∩ {x | x 1 ∈ tsupport (g : Point 2 → ℝ)} := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_apply 0) |>.inter
      ((isClosed_tsupport _).preimage (continuous_apply 1)))
    intro x hx
    rw [Function.mem_support, ht, Complex.ofReal_ne_zero, mul_ne_zero_iff] at hx
    exact ⟨subset_tsupport _ hx.1, subset_tsupport _ hx.2⟩
  rintro k x ⟨i, j, hij, he⟩
  have heq : x 0 = x 1 := by fin_cases i <;> fin_cases j <;> simp_all
  apply Function.notMem_support.mp
  intro hx
  obtain ⟨h₀, h₁⟩ := hs (support_iteratedFDeriv_subset k hx)
  exact Set.disjoint_left.mp hd h₀ (show x 0 ∈ tsupport (g : Point 2 → ℝ) by rw [heq]; exact h₁)

/-- The restriction of these same moment distributions to the OS test space
has the positive reflected norm furnished by the field law. -/
theorem positiveReflectedPairing {μ : FieldLaw} {M : MomentDistribution}
    {S : OsterwalderSchraderFamily 2} (hr : RepresentsFieldMoments μ M)
    (hs : ∀ n t, S.S n t = M n t.val) (hp : HasPositiveReflectedPairing μ) :
    ConstructiveQFT.Model.Ising3D.VarianceNormalizedSubsequentialLimit.HasPositiveReflectedPairing
      μ S.S := by
  obtain ⟨f, hc, ht, hpos⟩ := hp
  obtain ⟨t, hval, hmoment⟩ := (hr 2 ![reflectTest f, f]).2
  have hpair (x : Config 2 2) : t x = ((reflectTest f (x 0) * f (x 1) : ℝ) : ℂ) := by
    rw [hval, Fin.prod_univ_two]
    rfl
  let z : ZeroTest 2 2 :=
    ⟨t, vanishesOnDiagonal_of_disjoint (reflectTest_compactSupport_disjoint hc ht).2 hpair⟩
  have hz : S.S 2 z = ((∫ ω, ω (reflectTest f) * ω f ∂μ.toMeasure : ℝ) : ℂ) := by
    rw [hs]
    exact hmoment.trans (by simp [mixedMoment, Fin.prod_univ_two])
  exact ⟨f, reflectTest f, z, hc, ht, reflectTest_apply f, hpair, hz, by rw [hz]; exact hpos⟩

end AtlasTangent
end
