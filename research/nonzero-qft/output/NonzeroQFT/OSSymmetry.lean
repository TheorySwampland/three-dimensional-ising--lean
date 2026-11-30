module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.ContinuumField

/-! Permutation symmetry of joint distributions representing mixed field moments. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory
open scoped BigOperators

/-- The joint test is the external product of the given real tests. -/
def IsRealTensor {n : ℕ} (f : Fin n → RealTest) (t : Test 2 n) : Prop :=
  ∀ x, t x = (∏ i, f i (x i) : ℝ)

/-- Finite sums of real external products with complex coefficients are dense in the
joint Schwartz space. This is the density in Trèves, *Topological Vector Spaces,
Distributions and Kernels*, Theorem 51.6, iterated over the insertion labels and
with each complex factor expanded into its real and imaginary parts. -/
def SchwartzTensorDensity : Prop :=
  ∀ n : ℕ, Dense (Submodule.span ℂ
    {t : Test 2 n | ∃ f : Fin n → RealTest, IsRealTensor f t} : Set (Test 2 n))

/-- A continuous complex-linear functional is determined by its values on real external
products under Schwartz tensor density. -/
theorem eq_of_eqOn_realTensors (hdense : SchwartzTensorDensity) {n : ℕ}
    {A B : Test 2 n →L[ℂ] ℂ}
    (h : ∀ (f : Fin n → RealTest) (t : Test 2 n), IsRealTensor f t → A t = B t) : A = B :=
  ContinuousLinearMap.ext_on (hdense n) fun t ⟨f, ht⟩ => h f t ht

/-- The pointwise real external product determines the tensor witness uniquely. -/
theorem RepresentsFieldMoments.apply_realTensor {μ : FieldLaw} {M : MomentDistribution}
    (hM : RepresentsFieldMoments μ M) {n : ℕ} {f : Fin n → RealTest} {t : Test 2 n}
    (ht : IsRealTensor f t) : M n t = (mixedMoment μ f : ℂ) := by
  obtain ⟨_, u, hu, hMu⟩ := hM n f
  have htu : t = u := SchwartzMap.ext fun x => (ht x).trans (hu x).symm
  rwa [htu]

private def permuteTest {n : ℕ} (σ : Equiv.Perm (Fin n)) : Test 2 n →L[ℂ] Test 2 n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.piCongrLeft (R := ℝ) (fun _ : Fin n => Point 2) σ).symm

private theorem permuteTest_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (t : Test 2 n) (x : Config 2 n) : permuteTest σ t x = t (fun i => x (σ i)) := by
  change t ((Equiv.piCongrLeft (fun _ : Fin n => Point 2) σ).symm x) = _
  rfl

/-- Mixed moments are unchanged by permuting the real test factors. -/
theorem mixedMoment_permute (μ : FieldLaw) {n : ℕ} (f : Fin n → RealTest)
    (σ : Equiv.Perm (Fin n)) : mixedMoment μ (fun i => f (σ i)) = mixedMoment μ f := by
  unfold mixedMoment
  congr 1
  funext ω
  exact Equiv.prod_comp σ (fun i => ω (f i))

/-- The represented joint distributions are symmetric under permutation of all insertion
labels. Restricting this theorem to the zero-diagonal tests gives OS axiom E3. -/
theorem RepresentsFieldMoments.permutation_invariant {μ : FieldLaw} {M : MomentDistribution}
    (hM : RepresentsFieldMoments μ M) (hdense : SchwartzTensorDensity) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (f g : Test 2 n) (hfg : ∀ x, g x = f (fun i => x (σ i))) :
    M n f = M n g := by
  have h : (M n).comp (permuteTest σ) = M n := by
    apply eq_of_eqOn_realTensors hdense
    intro a t ht
    have hperm : IsRealTensor (fun i => a (σ.symm i)) (permuteTest σ t) := by
      intro x
      rw [permuteTest_apply, ht]
      congr 1
      simpa only [Equiv.symm_apply_apply] using
        Equiv.prod_comp σ (fun i => a (σ.symm i) (x i))
    change M n (permuteTest σ t) = M n t
    rw [hM.apply_realTensor hperm, hM.apply_realTensor ht, mixedMoment_permute]
  have hg : permuteTest σ f = g :=
    SchwartzMap.ext fun x => (permuteTest_apply σ f x).trans (hfg x).symm
  rw [← hg]
  exact (congrArg (fun A : Test 2 n →L[ℂ] ℂ => A f) h).symm

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
