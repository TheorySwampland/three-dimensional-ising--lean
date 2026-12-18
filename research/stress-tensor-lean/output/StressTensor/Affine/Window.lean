module

public import StressTensor.Affine.Comparison
public import StressTensor.Unit.Witness

/-! Physical magnetic probes of any finite order, including overlapping
magnetic windows. The only separation needed is from the affine window. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Observation (integral_abs_le_of_sq)
open UniqueCFT.Report.Response (size)
open StressTensor.Unit StressTensor.Measurement
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {m : ℕ} {f : Fin m → RealTest} {ρ : RealTest} {A : Tensor}
    {η κ l ω δ τ L : ℝ} {K : MixedKernel} {j : Channel}

theorem magnetic_size (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hf : IsCompactFamily f)
    (ho : ∀ i, ∀ y ∈ tsupport (f i : Point 2 → ℝ), 1 / 2 < ‖y‖) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℝ in atTop, ∃ T, Outside R T ∧
      SpinLocal T (magnetic z f R) ∧ size ν (magnetic z f R) ≤ B := by
  obtain ⟨B,hB,hb⟩ := magnetic_bounded hl f
  refine ⟨B,hB,?_⟩
  filter_upwards [hb, eventually_gt_atTop 0] with R hR hp
  obtain ⟨T,ht,he⟩ := magnetic_outer z hp hf ho
  exact ⟨T,he,ht, integral_abs_le_of_sq (ht.memLp_two ν.val) hB.le hR⟩

theorem CutComparison.window (hc : CutComparison ν ρ A η κ)
    (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hi : ∀ p ∈ tsupport (ρ : Point 2 → ℝ), ‖p‖ < 1 / 8)
    (hf : IsCompactFamily f)
    (ho : ∀ i, ∀ y ∈ tsupport (f i : Point 2 → ℝ), 1 / 2 < ‖y‖) :
    WindowComparison (X ν z ρ f A) η κ := by
  obtain ⟨B,hB,hb⟩ := magnetic_size hl hf ho
  obtain ⟨r',hr'⟩ := eventually_atTop.mp hb
  intro N
  obtain ⟨C,r,c,hC,hc',h⟩ := hc N
  refine ⟨C * B, max r r', c, by positivity, hc', ?_⟩
  intro R s t M L ha
  have hp := zero_lt_one.trans_le ha.radius
  obtain ⟨T,ht,hg,hu⟩ := hr' R (((le_max_right _ _).trans ha.large).trans ha.s_le)
  have hw := h R s t M L (ha.weaken (le_max_left _ _) le_rfl) T ht _ hg
  rw [X_eq ν t A z ρ f hp L hi, X_eq ν s A z ρ f hp M hi]
  rw [mul_right_comm C]
  exact hw.trans (mul_le_mul_of_nonneg_left hu (mul_nonneg hC (loss_nonneg _ _ _ ha)))

theorem profile_of_full {w : PolarizedWindow K j.polarization}
    (hl : IsFieldLimit ν (𝓝[>] 0) id z μ) (h : Regime l ω δ τ)
    (hc : CropBound ν j.polarization)
    (hf : FullComparison ν w.ρ j.polarization η κ)
    (hη : 0 < η) (hκ : 0 < κ) (hτ : τ ≤ l * η) (ht : τ ≤ (1-l)*κ - 4*l)
    (hw : CoarseLimit (X ν z w.ρ w.f j.polarization) ω
      (∫ p, polarizedIntegrand K j.polarization w.ρ w.f p)) :
    (profile ν l ω j.polarization).Response ν z w τ := by
  have hx := (cut_comparison hc hf).window hl w.inner w.family w.outer
  exact profile_response h hx hη hκ hτ ht hw

/-- An arbitrary nonzero exterior measurement may also fix a signed
normalization. This form does not prescribe a particular three-point test. -/
def profile_witness {u : ℝ → ℝ × ℝ}
    (hl : IsFieldLimit ν (𝓝[>] 0) id z μ) (h : Regime l ω δ τ)
    (hc : CropBound ν j.polarization) (hf : FullComparison ν ρ j.polarization η κ)
    (hη : 0 < η) (hκ : 0 < κ) (hτ : τ ≤ l * η) (ht : τ ≤ (1-l)*κ - 4*l)
    (hi : ∀ p ∈ tsupport (ρ : Point 2 → ℝ), ‖p‖ < 1 / 8) (hF : IsCompactFamily f)
    (ho : ∀ i, ∀ y ∈ tsupport (f i : Point 2 → ℝ), 1 / 2 < ‖y‖)
    (hn : L ≠ 0) (hw : CoarseLimit (X ν z ρ f j.polarization) ω L)
    (hr : Tendsto (fun R => window ν z ρ f R j.raw / j.amount (u R)) atTop (𝓝 (-L))) :
    (profile ν l ω j.polarization).Witness ν z u j τ :=
  let hx := (cut_comparison hc hf).window hl hi hF ho
  let hchange := window_change h hx hη hκ hτ ht
  let hlim := window_limit h hx hη hκ ht hw
  ⟨m,ρ,f,hF,hi,ho,L,hn,hchange,hlim,hr⟩

end StressTensor.Affine
end
