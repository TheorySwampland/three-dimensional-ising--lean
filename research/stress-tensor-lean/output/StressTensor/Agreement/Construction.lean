module

public import StressTensor.Agreement.Glue
public import StressTensor.Agreement.Sum
public import StressTensor.Contact.Exterior
import StressTensor.Trace

/-! From a single projected stress estimate and signed inner-shell
increments to an insertion on arbitrary overlapping magnetic windows.
The separated moments and all scalar units remain those of the input. -/

@[expose] public section
noncomputable section
namespace StressTensor.Agreement

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Contact (PredictionBound test_bound exterior_limit)
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}
    {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest}

/-- The only model-specific input to the exterior integration, besides
the nearest-site kernel limits, is the stress prediction bound. -/
theorem exterior_of_prediction (h : IsMagneticCFTLimit ν z μ R Δ)
    (hb : PredictionBound ν ℓ) (hK : HasSeparatedLimit ν z ℓ K) :
    ExteriorLimit ν z ℓ K :=
  fun _ _ hf _ hH _ hρ => exterior_limit h hb hK hH hf hρ

/-- The test functional is uniquely determined on its stated test class,
even though the structure stores values on other inputs. -/
theorem smeared_unique {T U : StressInsertion} (hT : HasSmearedLimit ν z ℓ T)
    (hU : HasSmearedLimit ν z ℓ U) (hH : IsTensorTest H) (hf : IsCompactFamily f) :
    T.smeared m H f = U.smeared m H f :=
  tendsto_nhds_unique (hT _ _ hf _ hH) (hU _ _ hf _ hH)

/-- Complete passage through the magnetic contact region, simultaneously
for all orders. It does not involve the primary or Ward laws. -/
theorem construct (h : IsMagneticCFTLimit ν z μ R Δ)
    (hK : HasSeparatedLimit ν z ℓ K)
    (hb : PredictionBound ν ℓ) (hd : DyadicBound ν z ℓ) :
    HasSmearedLimit ν z ℓ (insertion K) ∧ AgreesAtSeparation (insertion K) ∧
    IsTracelessWithContacts (insertion K) := by
  obtain ⟨hs, ha⟩ := realize (exterior_of_prediction h hb hK) (dyadic_removal hd)
  exact ⟨hs, ha, traceless_with_contacts hs⟩

/-- A rate for the continuum exterior approximation alone. This does
not give or require a rate of convergence in the lattice mesh. -/
theorem exterior_error (he : ExteriorLimit ν z ℓ K) (hd : DyadicBound ν z ℓ)
    (hH : IsTensorTest H) (hf : IsCompactFamily f) :
    ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      |(insertion K).smeared m H f - ∫ p in outside ρ, integrand K H f p| ≤ B * ρ^η := by
  obtain ⟨L, M, hw⟩ := test_bound hH hf
  obtain ⟨C, η, hC, hη, hb⟩ := hd m f hf H hH L M hw
  have hL := zero_lt_one.trans_le hw.radius
  have hcost := dyadicCost_pos hη
  refine ⟨(2*L+1)^3 * C * dyadicCost η * (2:ℝ)^η, η, by positivity, hη, ?_⟩
  intro ρ hρ hρ'
  have ht := (limits he (dyadic_removal hd) hH hf).1
  have hv := (he m f hf H hH ρ hρ).2
  have ha : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine le_of_tendsto (ht.sub hv).abs ?_
  filter_upwards [self_mem_nhdsWithin, ha.eventually_le_const hρ, hb] with a ha' hle hb'
  simpa only [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hρ.le, mul_assoc] using
    near_cost ha' hle hρ' hC hη hH hf hw hb'

end StressTensor.Agreement
end
