module

public import StressTensor.Mirror.Activate
public import StressTensor.Route.Pair.Signed
public import StressTensor.KernelScale.Prediction

/-! The sign of one magnetic-pair coefficient orients both lattice
channels. The test is taken at a separated center and works for every
fixed integer length, including each nearest-neighbor stencil. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror.Frame

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open scoped Topology RealInnerProductSpace

variable {B κ δ : ℝ}
    {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ c σ ρ : ℝ} {z : ℝ → NormalizationFactor}
    {hμ : IsSubsequentialScalingLimit ν p b μ}
    {k : Frame} {V : Point 2 → ℝ → Lp ℝ 2 μ.toMeasure}
    (hcf : IsConformalField μ Δ) {P : Native.Response hμ hcf.1}
    (hn : P.W Native.face ≠ 0)
    (hfu : Joint.ShellFusion (P.data V) Δ c) (hc : 0 < σ * c)

include hn hfu hc

theorem test_point (k : Frame) :
    ∃ t : ℝ, 0 < t ∧ 4 * (k.stretch * t) ≤ 1/8 ∧
      0 < σ * ⟪k.vector P (1/8),
        k.difference (P.data V) (UniqueCFT.Radial.axis 2) (k.stretch * t) (1/8)⟫ := by
  have h := k.fused P V hn hfu (UniqueCFT.Radial.axis 2) (by norm_num : (0:ℝ) < 1/8)
  have he := ((tendsto_const_nhds (x := k.vector P (1/8))).inner (𝕜 := ℝ) h).const_mul σ
  rw [real_inner_smul_right, ← mul_assoc, ← mul_assoc] at he
  have ht := he.eventually_const_lt (mul_pos (mul_pos hc
    (mul_pos zero_lt_two (norm_pos_iff.mpr hn))) (k.vector_pair hcf P hn))
  have hu : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1/32 :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_lt_const (by norm_num)
  obtain ⟨r, hp, hu', hr⟩ := (ht.and (hu.and self_mem_nhdsWithin)).exists
  change 0 < r at hr
  refine ⟨r / k.stretch, div_pos hr k.stretch_pos, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ k.stretch_pos.ne']
    linarith
  rw [mul_div_cancel₀ _ k.stretch_pos.ne']
  rw [real_inner_smul_right, mul_left_comm] at hp
  exact pos_of_mul_pos_right hp (by positivity)

variable (r : Realization ν p a μ) (hv : Joint.MagneticFamily ν p μ z V)

include hv in
theorem test (k : Frame) (h : ℕ) :
    SignedTest r (k.supported h) (k.vector P) σ := by
  obtain ⟨t, ht, hu, hp⟩ := test_point hcf hn hfu hc k
  cases k
  · exact Route.signed_test_Jface r (Kernel.cubic r hcf.1) (D := P.data V) hv h ht hu hp
  rw [stretch, one_mul] at hu hp
  exact Route.signed_test_J r (Kernel.cubic r hcf.1) (D := P.data V) hv h ht hu hp

variable (hf : IsFullScalingLimit ν p μ) (hsign : σ = 1 ∨ σ = -1)
    (hl : ProfileLine (LocalCharacter hμ k) δ (k.vector P)) (hpar : Admissible B κ δ)
    {h : ℕ} (hg : Growth (magnitude ν (k.supported h)) B (threshold B κ))

include hv hf hsign hl hpar hg

theorem centered (hr : 0 < ρ) :
    Tendsto (relative r (k.supported h) ρ) atTop
      (𝓝 (bulkMap μ ((σ / ‖k.vector P 1‖) • k.vector P ρ))) :=
  oriented_limit r hf hcf.1 hl hpar _ (k.character h) hg hsign
    (test hcf hn hfu hc r hv k h) hr

theorem moving {o : ℕ → Site} {x : Point 2}
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x)) (hr : 0 < ρ) :
    Tendsto (fun j => (magnitude ν (k.supported h) (1 / a j))⁻¹ •
      Kernel.forecast r o ρ j (Kernel.lift r j (reading ν ((k.supported h).shift (o j)))))
      atTop (𝓝 (bulkMap μ ((σ / ‖k.vector P 1‖) • shiftLp hμ x (k.vector P ρ)))) := by
  rw [← map_smul]
  exact KernelScale.shift_prediction_limit (t := fun _ => ρ)
    (c := fun j => (magnitude ν (k.supported h) (1 / a j))⁻¹)
    r ho (fun _ => k.supported h) (centered hcf hn hfu hc r hv hf hsign hl hpar hg hr)

end StressTensor.Mirror.Frame
end
