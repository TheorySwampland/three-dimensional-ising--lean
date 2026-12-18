module

public import StressTensor.Mirror.Orientation
public import StressTensor.Native.Reading
public import StressTensor.Route.Pair.Origin

/-! One pair of orthogonal probes for each frame. The diagonal and
face stencils use different lattice lengths but measure the same
multiple of the normalized continuum shear vector. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror.Frame

open Filter MeasureTheory QFTInfra.Foundation Matrix
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open UniqueCFT.Radial (radius_axis axis_dot axis_other)
open Primary.Frame (plus minus plus_radius minus_radius plus_dot_minus)
open scoped Topology RealInnerProductSpace

def probe : Frame → ℕ → SpinConfiguration → ℝ
  | .axis, h => Route.Jface h 0
  | .tilted, h => Route.J h 0

theorem supported (k : Frame) (h : ℕ) : SpinLocal (box (max 1 h)) (k.probe h) := by
  cases k
  · exact Route.Jface_box h
  · exact Route.J_box h

theorem character (k : Frame) (h : ℕ) : Character k (k.probe h) := by
  cases k
  · exact Route.Jface_character h
  · exact Route.J_character h

def directionE : Frame → Point 2
  | .axis => plus
  | .tilted => UniqueCFT.Radial.axis 0

def directionF : Frame → Point 2
  | .axis => minus
  | .tilted => UniqueCFT.Radial.axis 1

def stretch : Frame → ℝ
  | .axis => Real.sqrt 2
  | .tilted => 1

theorem stretch_ge_one (k : Frame) : 1 ≤ k.stretch := by
  cases k
  · exact Real.one_le_sqrt.mpr (by norm_num)
  · exact le_rfl

theorem stretch_pos (k : Frame) : 0 < k.stretch :=
  zero_lt_one.trans_le k.stretch_ge_one

theorem orthogonal (k : Frame) :
    radius k.directionE = 1 ∧ radius k.directionF = 1 ∧ k.directionE ⬝ᵥ k.directionF = 0 := by
  cases k
  · exact ⟨plus_radius, minus_radius, plus_dot_minus⟩
  exact ⟨radius_axis 0, radius_axis 1, by rw [directionE, directionF, axis_dot, axis_other (by decide)]⟩

def matrix : Frame → Tensor
  | .axis => Native.face
  | .tilted => Native.axial

def weight : Frame → ℝ
  | .axis => 1
  | .tilted => 2

theorem weight_pos (k : Frame) : 0 < k.weight := by cases k <;> norm_num [weight]

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ c t ρ : ℝ} {z : ℝ → NormalizationFactor} {D : Joint.ShellData μ}
    {hμ : IsSubsequentialScalingLimit ν p b μ} {hs : IsScaleCovariant μ Δ}

def difference (k : Frame) (D : Joint.ShellData μ) (x : Point 2) (r ρ : ℝ) :=
  D.pairForecast x k.directionE r ρ - D.pairForecast x k.directionF r ρ

def vector (k : Frame) (P : Native.Response hμ hs) :=
  Shear.cubeProfile hμ hs k.normal P.unit

variable (k : Frame) (P : Native.Response hμ hs)
    (V : Point 2 → ℝ → Lp ℝ 2 μ.toMeasure) (hn : P.W Native.face ≠ 0)

include hn in
theorem matrix_image (ρ : ℝ) :
    (P.data V).stress 0 ρ k.matrix = (k.weight * ‖P.W Native.face‖) • k.vector P ρ := by
  cases k
  · rw [weight, one_mul]
    exact P.face_image V hn ρ
  exact P.axial_image V hn ρ

include hn in
theorem shear_image (ρ : ℝ) :
    (P.data V).stress 0 ρ (Primary.shear k.directionE k.directionF) =
      (2 * ‖P.W Native.face‖) • k.vector P ρ := by
  cases k
  · rw [directionE, directionF, P.stress_zero, P.W_pair, Native.profile_smul, map_smul,
      ← P.stress_zero V, P.face_image V hn, smul_smul]
    rfl
  rw [directionE, directionF, ← Native.axial_eq]
  exact P.axial_image V hn ρ

include hn in
theorem fused (hf : Joint.ShellFusion (P.data V) Δ c) (x : Point 2) (hρ : 0 < ρ) :
    Tendsto (fun r : ℝ => ((2 * r) ^ (2 * Δ) / r ^ 3) • k.difference (P.data V) x r ρ)
      (𝓝[>] 0) (𝓝 ((c * (2 * ‖P.W Native.face‖)) • shiftLp hμ x (k.vector P ρ))) := by
  obtain ⟨he, hf', hd⟩ := k.orthogonal
  have h := hf x ρ hρ _ _ he hf' hd
  rw [P.stress_shift, k.shear_image P V hn, map_smul, smul_smul] at h
  exact h

theorem vector_pair (hcf : IsConformalField μ Δ) (Q : Native.Response hμ hcf.1)
    (hq : Q.W Native.face ≠ 0) :
    0 < ⟪k.vector Q (1/8), shiftLp hμ (UniqueCFT.Radial.axis 2) (k.vector Q (1/8))⟫ := by
  exact Native.unit_pair_pos hcf (Q.unit_direction hcf hq) (Q.unit_norm hq)
    (y := k.normal) (by cases k; exact Or.inl rfl; exact Or.inr rfl)

set_option maxHeartbeats 600000 in
theorem pair_norm (r : Realization ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hv : Joint.MagneticFamily ν p μ z D.magnetic) {h : ℕ → ℕ}
    (hh : Tendsto (fun j => a j * (h j : ℝ)) atTop (𝓝 t)) (ht : 0 < t)
    (hρ : 4 * (k.stretch * t) ≤ ρ) :
    Tendsto (fun j => (z (a j) : ℝ)^2 * magnitude ν (k.supported (h j)) (ρ / a j))
      atTop (𝓝 ‖k.difference D 0 (k.stretch * t) ρ‖) := by
  cases k
  · exact Route.norm_Jface r (Kernel.cubic r hs) hv hh ht hρ
  rw [stretch, one_mul] at hρ ⊢
  exact Route.norm_J r (Kernel.cubic r hs) hv hh ht hρ

end StressTensor.Mirror.Frame
end
