module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import IsingI.OrderedTests
import IsingI.Boundary

/-!
# The first two Wightman distributions

Centering and uniqueness of the Wick partner force the one-point
distribution to vanish. A common translation moves a positive reflected
pair into strictly ordered positive times, where the Wick kernel lies
inside the forward tube.
-/

@[expose] public section
noncomputable section
namespace IsingI

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.OsterwalderSchraderAxiom renaming timeReflection → reflectPoint
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTInfra.WickRotationReconstruction (IsWickPair wickRotate)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory Filter
open scoped Topology

/-- Real one-point tensors span all complex one-point tests. The full
moment distribution therefore vanishes on these tests for a centered law. -/
theorem moment_one_eq_zero {μ : FieldLaw} {M : MomentDistribution}
    (hμ : ∀ f : RealTest, (∫ ω : TemperedField, ω f ∂μ.toMeasure) = 0)
    (hm : RepresentsFieldMoments μ M) (f : Test 2 1) : M 1 f = 0 := by
  have hz (g : RealTest) :
      ∃ t : Test 2 1, (∀ x, t x = (g (x 0) : ℂ)) ∧ M 1 t = 0 := by
    obtain ⟨_, t, ht, he⟩ := hm 1 (fun _ => g)
    refine ⟨t, fun x => ?_, ?_⟩
    · simpa only [Fin.prod_univ_one] using ht x
    · simpa only [mixedMoment, Fin.prod_univ_one, hμ, Complex.ofReal_zero] using he
  let e := ContinuousLinearEquiv.funUnique (Fin 1) ℝ (Point 2)
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm f
  have hg (x : Config 2 1) : g (x 0) = f x := by
    change f (e.symm (e x)) = _
    rw [e.symm_apply_apply]
  obtain ⟨u, hu, hu0⟩ := hz (SchwartzMap.postcompCLM Complex.reCLM g)
  obtain ⟨v, hv, hv0⟩ := hz (SchwartzMap.postcompCLM Complex.imCLM g)
  have hsplit : f = u + Complex.I • v := by
    apply SchwartzMap.ext
    intro x
    change f x = u x + Complex.I * v x
    rw [hu, hv, SchwartzMap.postcompCLM_apply, SchwartzMap.postcompCLM_apply, hg]
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  rw [hsplit, map_add, map_smul, hu0, hv0, smul_zero, add_zero]

/-- Replacing the first Wightman distribution by zero gives a Wick partner
with the zero one-point kernel. Uniqueness then identifies its first entry. -/
theorem wick_one_eq_zero (μ : FieldLaw)
    (hμ : ∀ f : RealTest, (∫ ω : TemperedField, ω f ∂μ.toMeasure) = 0)
    (E : OS 2 E2.InteriorPositiveTime E4.Schwartz)
    (hr : IsSchwingerFamilyOf μ E) (R : WightmanFamily 2)
    (hw : IsWickPair E.S R.W)
    (hu : ∀ V : NPointFamily 2, IsWickPair E.S V → V = R.W) :
    R.W 1 = 0 := by
  obtain ⟨M, hm, _, hs, _⟩ := hr
  let V : NPointFamily 2 := Function.update R.W 1 0
  have hV : IsWickPair E.S V := by
    intro n
    by_cases h : n = 1
    · subst n
      refine ⟨fun _ => 0, differentiableOn_const _, ?_, ?_⟩
      · intro f η _
        simp only [V, Function.update_self, Pi.zero_apply, zero_mul, integral_zero]
        exact tendsto_const_nhds
      · intro f
        simp only [hs, moment_one_eq_zero hμ hm, zero_mul, integral_zero]
    · simp only [V, Function.update_of_ne h]
      exact hw n
  rw [← hu V hV]
  exact Function.update_self _ _ _

/-- Translate both arguments of a reflected product by the same vector.
Compactness gives a time strictly above the support of the original test. -/
theorem ordered_translate_reflected_product
    (f : RealTest) (hc : HasCompactSupport (f : Point 2 → ℝ))
    (hp : tsupport (f : Point 2 → ℝ) ⊆ {x | 0 < x 0})
    (t : Test 2 2) (ht : ∀ x, t x = (f (reflectPoint 2 (x 0)) * f (x 1) : ℝ)) :
    ∃ (a : Point 2) (g : Test 2 2), (∀ x, g x = t (fun i => x i + a)) ∧
      tsupport (g : Config 2 2 → ℂ) ⊆ orderedPositiveTimeRegion 2 2 := by
  have hK : IsCompact (tsupport (f : Point 2 → ℝ)) := hc
  obtain ⟨T, hT⟩ := hK.bddAbove_image (f := fun x : Point 2 => x 0)
    (continuous_apply _).continuousOn
  let b : Point 2 := fun i => if i = 0 then T + 1 else 0
  let g := SchwartzMap.compSubConstCLM ℂ (fun _ : Fin 2 => b) t
  refine ⟨-b, g, ?_, ?_⟩
  · intro x
    change t (fun i => x i - b) = _
    simp only [sub_eq_add_neg]
  let u : Config 2 2 → Point 2 := fun x => reflectPoint 2 (x 0 - b)
  let v : Config 2 2 → Point 2 := fun x => x 1 - b
  have hu : Continuous u := by
    apply continuous_pi
    intro i
    by_cases hi : i = 0 <;> simp only [u, reflectPoint, hi, ↓reduceIte] <;> fun_prop
  have hv : Continuous v := by unfold v; fun_prop
  let K := tsupport (f : Point 2 → ℝ)
  have hg : tsupport (g : Config 2 2 → ℂ) ⊆ (u ⁻¹' K) ∩ (v ⁻¹' K) := by
    refine closure_minimal ?_ ((hK.isClosed.preimage hu).inter (hK.isClosed.preimage hv))
    intro x hx
    change t (fun i => x i - b) ≠ 0 at hx
    rw [ht, Complex.ofReal_ne_zero, mul_ne_zero_iff] at hx
    exact ⟨subset_tsupport _ hx.1, subset_tsupport _ hx.2⟩
  intro x hx
  have hx₀ : u x ∈ K := (hg hx).1
  have hx₁ : v x ∈ K := (hg hx).2
  have hupper : u x 0 ≤ T := hT ⟨u x, hx₀, rfl⟩
  have hleft : 0 < u x 0 := hp hx₀
  have hright : 0 < v x 0 := hp hx₁
  simp only [u, v, b, reflectPoint, Pi.sub_apply, ↓reduceIte] at hupper hleft hright
  have h₀ : 0 < x 0 0 := by linarith
  have h₁ : x 0 0 < x 1 0 := by linarith
  simp [orderedPositiveTimeRegion, Fin.forall_fin_two, h₀, h₁, h₀.trans h₁]

/-- The same nonzero pairing can be detected on a zero-diagonal test whose
entire closed support lies at strictly ordered positive times. -/
theorem exists_ordered_two_nonzero {μ : FieldLaw}
    {E : OS 2 E2.InteriorPositiveTime E4.Schwartz}
    (hr : IsSchwingerFamilyOf μ E) (hp : HasPositiveReflectedPairing μ) :
    ∃ g : ZeroTest 2 2, tsupport (g.val : Config 2 2 → ℂ) ⊆ orderedPositiveTimeRegion 2 2 ∧
      E.S 2 g ≠ 0 := by
  obtain ⟨M, hm, he, hs, _⟩ := hr
  obtain ⟨f, hc, hf, hpos⟩ := hp
  obtain ⟨_, t, ht, hmt⟩ := hm 2 ![reflectTest f, f]
  have ht' (x : Config 2 2) : t x = (f (reflectPoint 2 (x 0)) * f (x 1) : ℝ) := by
    simpa [Fin.prod_univ_two] using ht x
  obtain ⟨a, g, hg, hsup⟩ := ordered_translate_reflected_product f hc hf t ht'
  have hmg : M 2 g = M 2 t := by
    apply he 2 1 a (by simp) t g
    simpa only [Matrix.one_mulVec] using hg
  let g' : ZeroTest 2 2 := ⟨g, vanishesOnDiagonal_of_ordered hsup⟩
  refine ⟨g', hsup, ?_⟩
  rw [hs]
  change M 2 g ≠ 0
  rw [hmg, hmt, Complex.ofReal_ne_zero]
  simpa [mixedMoment, Fin.prod_univ_two] using hpos.ne'

/-- Every two-point kernel representing these Schwinger data is nonzero
on the Wick image of the strict positive-time region. -/
theorem exists_ordered_wick_two_ne_zero {μ : FieldLaw}
    {E : OS 2 E2.InteriorPositiveTime E4.Schwartz}
    (hr : IsSchwingerFamilyOf μ E) (hp : HasPositiveReflectedPairing μ)
    {F : ComplexConfig 2 2 → ℂ}
    (hF : ∀ f : ZeroTest 2 2, E.S 2 f = ∫ x : Config 2 2, F (wickRotate x) * f.val x) :
    ∃ x ∈ orderedPositiveTimeRegion 2 2, F (wickRotate x) ≠ 0 := by
  obtain ⟨g, hsup, hne⟩ := exists_ordered_two_nonzero hr hp
  by_contra! hzero
  apply hne
  rw [hF]
  have h (x : Config 2 2) : F (wickRotate x) * g.val x = 0 := by
    by_cases hx : g.val x = 0
    · exact mul_eq_zero_of_right _ hx
    · exact mul_eq_zero_of_left (hzero x (hsup (subset_tsupport _ hx))) _
  simp only [h, integral_zero]

/-- A zero two-point boundary would force its holomorphic kernel to
vanish throughout the forward tube, including the rotated ordered test. -/
theorem wick_two_ne_zero (μ : FieldLaw)
    (E : OS 2 E2.InteriorPositiveTime E4.Schwartz)
    (hr : IsSchwingerFamilyOf μ E) (hp : HasPositiveReflectedPairing μ)
    (R : WightmanFamily 2) (hw : IsWickPair E.S R.W) : R.W 2 ≠ 0 := by
  intro hzero
  obtain ⟨F, hF, hb, hS⟩ := hw 2
  rw [hzero] at hb
  obtain ⟨x, hx, hne⟩ := exists_ordered_wick_two_ne_zero hr hp hS
  exact hne (eq_zero_of_boundary_zero hF hb _ (wickRotate_mem_forwardTube hx))

end IsingI
end
