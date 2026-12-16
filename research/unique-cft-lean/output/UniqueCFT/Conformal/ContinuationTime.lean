module

public import UniqueCFT.Conformal.Continuation
public import UniqueCFT.Conformal.LowOrder
public import UniqueCFT.Conformal.WardPatch

/-! For the Ising limit the time component of the Ward equation need only
be verified as one germ in each even degree at least four. The patch may
depend on the degree and need not approach any coincidence diagonal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {Δ : ℝ} {n : ℕ}

/-- One time-axis Ward germ for each higher even moment. -/
def HigherEvenLocalTimeWardIdentity (Δ : ℝ) (K : CorrelationKernel) : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∃ x : Config 2 n, Function.Injective x ∧
    ∀ᶠ y in 𝓝 x, timeWardResidual Δ K y = 0

theorem wardOperator_time (Δ : ℝ) (K : CorrelationKernel) (x : Config 2 n) :
    wardOperator Δ (Pi.single 0 1) (K n) x = timeWardResidual Δ K x := by
  simp only [wardOperator, timeWardResidual, single_dotProduct, one_mul]

/-- Extend the time equation from one germ to the entire separated locus. -/
theorem time_ward_of_germ (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) {x : Config 2 n} (hx : Function.Injective x)
    (hg : ∀ᶠ y in 𝓝 x, timeWardResidual Δ K y = 0) (z : Config 2 n) (hz : Function.Injective z) :
    timeWardResidual Δ K z = 0 := by
  rw [← wardOperator_time]
  exact wardOperator_eq_zero_of_germ (separated_kernel_analytic (ν := ν) hμ hK n) hx
    (hg.mono fun y hy => (wardOperator_time Δ K y).trans hy) z hz

/-- This implication only uses the analyticity of the critical kernels.
Scale covariance enters when one recovers the remaining orders and directions. -/
theorem HigherEvenLocalTimeWardIdentity.higher_even_time_ward
    (h : HigherEvenLocalTimeWardIdentity Δ K)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K) :
    HigherEvenTimeWardIdentity Δ K := by
  intro n hn he z hz
  obtain ⟨x, hx, hg⟩ := h n hn he
  exact time_ward_of_germ (ν := ν) hμ hK hx hg z (fun _ _ e => hz (congrFun e 0))

/-- In a scale-covariant Ising limit, one open Ward patch per higher
even degree is necessary and sufficient for full conformal covariance. -/
theorem conformal_iff_higher_even_local_time_ward
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hK : RepresentsSeparatedMoments μ K) :
    IsConformallyCovariant Δ K ↔ HigherEvenLocalTimeWardIdentity Δ K := by
  constructor
  · intro hc n _ _
    obtain ⟨x, hx, _⟩ := isPathConnected_distinct_config n
    refine ⟨x, hx, ?_⟩
    obtain ⟨_, _, hk⟩ := hK
    filter_upwards [(isOpen_distinct_config n).mem_nhds hx] with y hy
    rw [← wardOperator_time]
    exact ward_of_conformal hc (fun m => (hk m).1) n y hy (Pi.single 0 1)
  · exact fun h => (conformal_iff_higher_even_time_ward hμ hs hK).mpr
      (h.higher_even_time_ward hμ hK)

end UniqueCFT
end
