module

public import StressTensor.KernelGerm.Event

/-! Test a weak residual by an inner event times one likelihood kernel.
The limiting test is measured in a controllable enlargement of the inner
region. Only the projection of the residual onto this enlargement enters
the estimate. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelGerm

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT UniqueCFT.Transfer UniqueCFT.Mixing UniqueCFT.Entropy.Kosaki
open UniqueCFT.Coupling (localField localField_le law limit_law)
open UniqueCFT.Observation.Gaussian
open StressTensor.KernelScale (space)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {A T : ℕ → Finset Site} {U V : Set (Point 2)} {r : Realization ν p a μ}
    {k : ℕ → ℕ} {x y : Lp ℝ 2 μ.toMeasure} {s : Set TemperedField}
    {F B : ℕ → SpinConfiguration → ℝ}

theorem ProjectsTo.report (h : ProjectsTo r A k x y) (hf : Represents r A x F)
    (hb : EventAt r A k s B) (hs : MeasurableSet[localField V] s)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : ℕ → Coupling.Space → E} {X : Coupling.Space → E}
    (ms : ∀ n, Measurable (S n))
    (mx : Measurable[MeasurableSpace.comap Prod.fst (localField V)] X)
    (ht : ∀ᵐ ω ∂law μ, Tendsto (fun n => S n ω) atTop (𝓝 (X ω))) (u : E) :
    ∃ c : ℝ, |c| ≤ envelope (law μ) X (bulkMap μ ((space μ V).starProjection y)) u ∧
      Tendsto (fun n => ∫ ω, (F (k n) (r.spin (k n) ω) * B (k n) (r.spin (k n) ω)) *
        kernel (S n ω) u ∂law μ) atTop (𝓝 c) := by
  let I := s.indicator (fun _ => (1 : ℝ))
  let Y (ω : Coupling.Space) := I ω.1 * kernel (X ω) u
  let K := Real.exp (‖u‖ ^ 2 / 2)
  have hi : Measurable[localField V] I := measurable_const.indicator hs
  have hm : Measurable[(localField V).comap Prod.fst] Y := by
    have h₀ : @Measurable Coupling.Space TemperedField
        ((localField V).comap Prod.fst) (localField V) Prod.fst := measurable_iff_comap_le.mpr le_rfl
    exact (hi.comp h₀).mul ((continuous_shift_kernel u).measurable.comp mx)
  have he (ω : Coupling.Space) : |Y ω| ≤ kernel (X ω) u := by
    unfold Y
    rw [abs_mul, abs_of_pos (kernel_pos _ _)]
    refine mul_le_of_le_one_left (kernel_pos _ _).le ?_
    by_cases h : ω.1 ∈ s <;> simp [I, h]
  obtain ⟨b, hmem, _, hbe⟩ := bounded_lpMeas_pullback (limit_law μ) (localField_le V)
    (Real.exp_pos _).le hm (fun ω => (he ω).trans (kernel_le _ _))
  refine ⟨⟪b,y⟫, ?_, ?_⟩
  · have hp := Submodule.starProjection_inner_eq_zero y b (show b ∈ space μ V from hmem)
    rw [inner_sub_left, real_inner_comm b y,
      real_inner_comm b ((space μ V).starProjection y), sub_eq_zero] at hp
    rw [hp]
    refine envelope_inner ?_ (mx.mono ?_ le_rfl)
    · exact hbe.mono fun ω hω => (congrArg abs hω).trans_le (he ω)
    · exact (MeasurableSpace.comap_mono (localField_le V)).trans
        (limit_law μ).measurable.comap_le
  simp only [mul_assoc]
  refine h.reading hf (H := fun n ω => B (k n) (r.spin (k n) ω) *
    kernel (S n ω) u) ?_ (C := K) ?_ ?_
  · intro n
    exact (((Reads.measurable (hb.reads (k n))).comp (r.measure (k n)).measurable)).mul
      ((continuous_shift_kernel u).measurable.comp (ms n))
  · intro n ω
    rw [abs_mul, abs_of_pos (kernel_pos _ _)]
    exact (mul_le_of_le_one_left (kernel_pos _ _).le (hb.bound _ _)).trans (kernel_le _ _)
  filter_upwards [hbe, hb.limit, ht] with ω hω he' hs'
  rw [hω]
  exact he'.mul (((continuous_shift_kernel u).tendsto _).comp hs')

end StressTensor.KernelGerm
end
