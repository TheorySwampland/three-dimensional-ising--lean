module

public import UniqueCFT.Field.Ordered.Approximation
public import UniqueCFT.Field.Ordered.Tilt

/-! Strictly time-ordered compact products are total on the positive
local sigma-algebra of every actual tangent. Vanishing against powers
of one test suffices after removing coincident times in the bulk norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.OrderedTest

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Submodule
open QFTModel.Ising3D.QuantumFieldTheory Coupling
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

theorem integral_zero_of_orthogonal (hμ : IsSubsequentialScalingLimit ν p a μ)
    {g : Lp ℂ 2 μ.toMeasure} (hg : g ∈ (Submodule.span ℂ (vectors hμ))ᗮ)
    {s : Set TemperedField} (hs : MeasurableSet[localField positiveTime] s) :
    ∫ ω in s, g ω ∂μ.toMeasure = 0 := by
  have hi := (Lp.memLp g).integrable (by norm_num)
  have hzero (L : ℂ →L[ℝ] ℝ) : L (∫ ω in s, g ω ∂μ.toMeasure) = 0 := by
    rw [← L.integral_comp_comm hi.integrableOn]
    refine integral_zero_of_power_pairings hμ (L.comp_memLp g)
      (L.continuous.measurable.comp (Lp.stronglyMeasurable g).measurable) ?_ hs
    intro f n
    obtain ⟨u, hu, he⟩ := power_mem hμ f.property.1 f.property.2 n
    have hg' : g ∈ (Submodule.span ℂ (vectors hμ)).topologicalClosureᗮ := by
      rwa [Submodule.orthogonal_closure]
    have hpair := (Submodule.mem_orthogonal _ _).mp hg' u hu
    have hp : Integrable (fun ω => ⟪u ω, g ω⟫) μ.toMeasure := L2.integrable_inner _ _
    refine Eq.trans ?_ ((L.integral_comp_comm hp).trans ?_)
    · apply integral_congr_ae
      filter_upwards [he] with ω hω
      rw [RCLike.inner_apply, hω, ← Complex.ofReal_pow, Complex.conj_ofReal,
        mul_comm (g ω), ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
      rfl
    · rw [← L2.inner_def, hpair, map_zero]
  exact Complex.ext (hzero Complex.reCLM) (hzero Complex.imCLM)

theorem total (hμ : IsSubsequentialScalingLimit ν p a μ) :
    lpMeas ℂ ℂ (localField positiveTime) 2 μ.toMeasure ≤
      (Submodule.span ℂ (vectors hμ)).topologicalClosure := by
  intro b hb
  refine Lp.induction_stronglyMeasurable (localField_le positiveTime)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun v => v ∈ (Submodule.span ℂ (vectors hμ)).topologicalClosure) ?_ ?_ ?_ b
    (mem_lpMeas_iff_aestronglyMeasurable.mp hb)
  · intro c s hs hρ
    change indicatorConstLp 2 (localField_le _ _ hs) hρ.ne c ∈
      (Submodule.span ℂ (vectors hμ)).topologicalClosure
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro g hg
    rw [L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ, integral_zero_of_orthogonal hμ hg hs,
      inner_zero_right]
  · intro f g _ _ _ _ _ hf hg
    exact Submodule.add_mem _ hf hg
  · exact (Submodule.isClosed_topologicalClosure _).preimage continuous_subtypeVal

theorem closure_span (hμ : IsSubsequentialScalingLimit ν p a μ) :
    (Submodule.span ℂ (vectors hμ)).topologicalClosure =
      lpMeas ℂ ℂ (localField positiveTime) 2 μ.toMeasure := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (isClosed_aestronglyMeasurable (localField_le _))) (total hμ)
  rintro _ ⟨n, u, rfl⟩
  exact u.vector_mem hμ

end UniqueCFT.OrderedTest
end
