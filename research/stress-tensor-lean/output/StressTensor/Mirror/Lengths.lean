module

public import StressTensor.Mirror.Sliding

/-! The full fixed-length statements. The two channels and every fixed
integer length use the same continuum orientation, and the norm ratio
converges to the exact cubic power before calibration of the amplitude. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {b : ℕ → ℝ} {μ : FieldLaw}
    {Δ c σ : ℝ} {z : ℝ → NormalizationFactor}
    {hμ : IsSubsequentialScalingLimit ν p b μ}
    {V : Point 2 → ℝ → Lp ℝ 2 μ.toMeasure}

def Sliding (a : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ r : ℝ in atTop, ∀ t : ℝ, r ≤ t →
      c * (t/r)^(-3-ε) ≤ a t / a r ∧ a t / a r ≤ C * (t/r)^(-3+ε)

theorem fixed_lengths (hcf : IsConformalField μ Δ) {P : Native.Response hμ hcf.1}
    (hsim : Shear.Simple hμ hcf.1) (hn : P.W Native.face ≠ 0)
    (hf : IsFullScalingLimit ν p μ) (hv : Joint.MagneticFamily ν p μ z V)
    (hfu : Joint.ShellFusion (P.data V) Δ c) (hsign : σ = 1 ∨ σ = -1)
    (hc : 0 < σ * c) (k : Frame) (f : ℕ) :
    (∀ᶠ t : ℝ in atTop, 0 < magnitude ν (k.supported f) t) ∧
    (∀ ρ : ℝ, 0 < ρ → Tendsto (fun R : ℝ => magnitude ν (k.supported f) (ρ * R) /
      magnitude ν (k.supported f) R) atTop (𝓝 ((ρ^3)⁻¹))) ∧
    Sliding (magnitude ν (k.supported f)) ∧
    ∀ {a : ℕ → ℝ} (r : Realization ν p a μ) (x : Point 2) (o : ℕ → Site),
      Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x) → ∀ ρ : ℝ, 0 < ρ →
      Tendsto (fun j => (magnitude ν (k.supported f) (1 / a j))⁻¹ •
        Kernel.forecast r o ρ j (Kernel.lift r j (reading ν ((k.supported f).shift (o j)))))
        atTop (𝓝 (bulkMap μ ((σ / ‖k.vector P 1‖) • shiftLp hμ x (k.vector P ρ)))) := by
  obtain ⟨B, κ, d, hb, hl⟩ := parameters hcf hsim hn
  have hg := Frame.fixed_growth hcf hn hfu hc hv hf hsign (hl k) hb f
  have hp := (retained hf hcf.1 (hl k).line hb _ (k.character f) hg).mono fun _ ht => ht.1
  have hr (ρ : ℝ) (hρ : 0 < ρ) :=
    Frame.fixed_ratio_cubic hcf hn hfu hc hv hf hsign (hl k) hb f hρ
  refine ⟨hp, hr, ?_, fun r _ _ ho _ hρ =>
    Frame.fixed_moving hcf hn hfu hc hv hf hsign (hl k) hb f r ho hρ⟩
  intro ε he
  refine sliding_of_ratio ?_ (hr 2 zero_lt_two) he
  filter_upwards [hp, inside_eventually (box (max 1 f))] with r hr' hi
  exact ⟨hr', fun _ ht => Q_antitone ν (k.supported f) hi ht⟩

end StressTensor.Mirror
end
