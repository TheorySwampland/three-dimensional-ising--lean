module

public import StressTensor.Separation.Outer
public import StressTensor.Separation.Resolution
public import StressTensor.Separation.Interpolation
import Mathlib.Tactic.Linarith

/-! Restriction of one two-point sphere state to an oriented plane.
The outer state incorporates the inverse rotation of the plane. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter UniqueCFT.Radial Unitarity
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hcf : IsConformalField μ Δ}
    {V : ℂ → ℂ → ℂ} {H : ℂ → ℂ} {X Y : ℂ → Space μ}

def annulus (u : ℂ) : Prop := 0 < ‖u‖ ∧ ‖u‖ < 2

theorem wave_norm (θ : ℝ) : ‖wave 1 θ‖ = 1 := by
  simp [wave]

theorem annulus_wave (θ : ℝ) : annulus (wave 1 θ) := by
  norm_num [annulus,wave_norm]

theorem annulus_one : annulus 1 := by norm_num [annulus]

theorem annulus_near : ∀ᶠ z in 𝓝 (0 : ℂ), annulus (1 + z) := by
  have h : Tendsto (fun z : ℂ => ‖1+z‖) (𝓝 0) (𝓝 1) := by
    simpa using (continuous_const.add (continuous_id (X := ℂ)) :
      Continuous (fun z : ℂ => 1 + z)).norm.continuousAt (x := 0) |>.tendsto
  exact (h.eventually (lt_mem_nhds zero_lt_one)).and
    (h.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))

structure Polar (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) (V : ℂ → ℂ → ℂ) (H : ℂ → ℂ)
    (X Y : ℂ → Space μ) : Prop where
  inner : ∀ n : ℕ, ContDiffAt ℝ n X 1
  outer : ∀ n : ℕ, ContDiffAt ℝ n Y 0
  pairing : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ v : ℂ in 𝓝 (r : ℂ), ∀ u, annulus u →
    power (2*Δ) r * V ((r : ℂ)*u) v = (⟪S hcf.1 (-Real.log r) (X u),Y v⟫ : ℂ)
  circle : ∀ θ : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, power (2*Δ) r *
    V ((r : ℂ)*wave 1 θ) ((r : ℂ)*wave 1 θ) =
    (⟪S hcf.1 (-Real.log r) (X (wave 1 θ)),Y ((r : ℂ)*wave 1 θ)⟫ : ℂ)
  vacuum : ∀ᶠ v : ℂ in 𝓝 0, ∀ u, annulus u →
    (⟪component hcf.1 0 (X u),Y v⟫ : ℂ) = power (-2*Δ) ‖u‖ * H v
  mode : ∀ q, 0 < q → ∀ u, annulus u → component hcf.1 q (X u) =
    ‖u‖ ^ (q - 2*Δ) • turn hμ 0 1 (u.arg / 2) (component hcf.1 q (X 1))

def channel (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) (X Y : ℂ → Space μ) (q : ℝ) (k : ℤ) (v : ℂ) : ℂ :=
  extract k (fun θ => (⟪turn hμ 0 1 (θ/2) (component hcf.1 q (X 1)),Y v⟫ : ℂ))

theorem component_frequency (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) (x : Space μ) (q : ℝ) (hq : 0 < q) (y : Space μ) :
    Frequencies q (fun θ => (⟪turn hμ 0 1 (θ/2) (component hcf.1 q x),y⟫ : ℂ)) := by
  convert projected_fourier hμ hcf q hq x (innerSL ℝ y) using 1
  funext t
  exact congrArg Complex.ofReal (real_inner_comm _ _)

theorem Polar.channel_smooth (h : Polar hμ hcf V H X Y)
    {q : ℝ} (hq : 0 < q) (k : ℤ) (n : ℕ) :
    ContDiffAt ℝ n (channel hμ hcf X Y q k) 0 := by
  refine smooth_extract (fun v => component_frequency hμ hcf (X 1) q hq (Y v)) ?_ k
  intro t
  exact (readout (turn hμ 0 1 (t/2) (component hcf.1 q (X 1)))).contDiff.contDiffAt.comp
    0 (h.outer n)

theorem Polar.polar_component (h : Polar hμ hcf V H X Y)
    {q : ℝ} (hq : 0 < q) {u : ℂ} (hu : annulus u) (v : ℂ) :
    (⟪component hcf.1 q (X u),Y v⟫ : ℂ) =
      ∑ k ∈ band q, channel hμ hcf X Y q k v * angularPower (q-2*Δ) k u := by
  rw [h.mode q hq u hu, sphere_smul_left, Complex.ofReal_mul,
    (component_frequency hμ hcf (X 1) q hq (Y v)).reconstruct u.arg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem Polar.circle_component (h : Polar hμ hcf V H X Y)
    {q : ℝ} (hq : 0 < q) (θ : ℝ) (v : ℂ) :
    (⟪component hcf.1 q (X (wave 1 θ)),Y v⟫ : ℂ) =
      ∑ k ∈ band q, wave k θ * channel hμ hcf X Y q k v := by
  rw [h.polar_component hq (annulus_wave θ)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hw : wave k (wave 1 θ).arg = wave k θ := by
    have he (a : ℝ) : wave k a = (wave 1 a)^k := by
      rw [wave, wave, Int.cast_one, one_mul, ← Complex.exp_intCast_mul]
      congr 1
      ring
    have hh : wave 1 (wave 1 θ).arg = wave 1 θ := by
      have hh := Complex.norm_mul_exp_arg_mul_I (wave 1 θ)
      rw [wave_norm, Complex.ofReal_one, one_mul] at hh
      exact (show wave 1 (wave 1 θ).arg =
        Complex.exp ((wave 1 θ).arg * Complex.I) by simp [wave]).trans hh
    rw [he,hh,← he]
  simp only [angularPower, hw, wave_norm, Real.one_rpow, Complex.ofReal_one, one_mul, mul_comm]

end StressTensor.Separation
end
