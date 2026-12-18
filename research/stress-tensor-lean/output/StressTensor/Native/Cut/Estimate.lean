module

public import StressTensor.Native.Cut.Bound
public import StressTensor.Joint.Spin.Projection

/-! Pass the microscopic first absolute moment estimate to an operator
norm on the entire exterior of the Euclidean unit ball, by predicting
across the gap between the concentric cubes of radii 1/4 and 1/2. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Cut

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open MeasureTheory StressTensor.Affine
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} {ρ : RealTest} {R M : ℝ} {s : ℕ} {A : Tensor}

open UniqueCFT.Transfer UniqueCFT.Coupling
open UniqueCFT.Report.Response (size)
open KernelScale Submodule

variable {K B : ℝ} {n : ℕ} {x : Ambient μ}
    {w : Realization ν p a μ}

def Bound (ν : CriticalState) (ρ : RealTest) (A : Tensor) (R : ℝ) (s : ℕ) (M K : ℝ) : Prop :=
  ∀ T, Outside R T → ∀ G, SpinLocal T G → |cut ν ρ A G R s M| ≤ K * size ν G

theorem surface_outside (ha : 0 < a n) :
    Outside (a n)⁻¹ (Kernel.surface a (fun _ => 0) (1/2) n) := by
  intro i hi
  have h := (Kernel.mem_outer.mp (Kernel.layer_subset a (fun _ => 0) (1/2) n hi)).2
  rw [sub_zero, div_eq_mul_inv] at h
  rw [Unit.norm_location (inv_pos.mpr ha), lt_div_iff₀ (inv_pos.mpr ha)]
  exact Nat.lt_of_floor_lt h

theorem Bound.forecast (h : Bound ν ρ A (a n)⁻¹ s M K) (w : Realization ν p a μ)
    (hK : 0 ≤ K) :
    ‖Kernel.forecast w (fun _ => 0) (1/2) n
      (Kernel.lift w n (source ν ρ (a n)⁻¹ s M A))‖ ≤ K := by
  let X := source ν ρ (a n)⁻¹ s M A
  apply Joint.norm_projection_of_pair w hK (Lp.stronglyMeasurable X).measurable
    (Kernel.lift_ae w n (EventuallyEq.rfl (f := ⇑X)))
  intro G hG
  rw [source_pair (hG.memLp_two ν.val)]
  exact h _ (surface_outside (w.limit.1.1 n)) _ hG

variable {s : ℕ → ℕ} {M : ℕ → ℝ}

theorem projection_bound (w : Realization ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hB : ∀ᶠ n in atTop, ‖source ν ρ (a n)⁻¹ (s n) (M n) A‖ ≤ B)
    (hM : ∀ᶠ n in atTop, 0 ≤ M n)
    (hfit : ∀ᶠ n in atTop, (s n:ℝ) * M n ≤ (a n)⁻¹/16)
    (hK : 0 ≤ K) (h : ∀ᶠ n in atTop, Bound ν ρ A (a n)⁻¹ (s n) (M n) K)
    (hw : Kernel.Weak (bulkMap μ) (fun n =>
      Kernel.lift w n (source ν ρ (a n)⁻¹ (s n) (M n) A)) x) :
    ‖(space μ {y | 1/2 < dist y (0 : Point 2)}).starProjection x‖ ≤ K := by
  let u n := Kernel.lift w n (source ν ρ (a n)⁻¹ (s n) (M n) A)
  have hu : ∀ᶠ n in atTop, ‖u n‖ ≤ B :=
    hB.mono fun n hn => ((Kernel.lift w n).norm_map _).trans_le hn
  have hl : ∀ᶠ n in atTop, u n ∈ spinSpace (w.measure n)
      (Kernel.inner a (fun _ => 0) (1/4) n) := by
    filter_upwards [hM,hfit] with n hm hf
    refine Kernel.lift_mem w n ?_ (source_ae ν ρ (a n)⁻¹ (s n) (M n) A)
    exact (raw_local (inv_pos.mpr (w.limit.1.1 n)) hm hf).mono
      (outer_subset le_rfl (w.limit.1.1 n))
  have ht := Kernel.shell_limit w hs (o := fun _ => 0) (Kernel.zero_center a)
    (m := 1/4) (t := 1/2) (by norm_num) (by norm_num) hw hu hl
  have hd := ht.norm
  rw [LinearIsometry.norm_map] at hd
  exact le_of_tendsto hd (h.mono fun _ hn => hn.forecast w hK)

theorem exterior_bound {E : ExteriorForm μ}
    (h : ∀ G : Outer μ, E.eval A G = ⟪x,G.val⟫)
    (hK : 0 ≤ K)
    (hp : ‖(space μ {y | 1/2 < dist y (0 : Point 2)}).starProjection x‖ ≤ K) :
    ‖E.eval A‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro G
  have hg : G.val ∈ space μ {y | 1/2 < dist y (0 : Point 2)} := by
    refine localSpace_mono μ ?_ G.property
    intro y hy
    change 1/2 < dist y (0 : Point 2)
    rw [dist_zero_right]
    linarith only [show 1 < radius y from hy, Shear.radius_bound y]
  rw [Real.norm_eq_abs, h, ← starProjection_eq_self_iff.mpr hg,
    ← inner_starProjection_left_eq_right]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))

end StressTensor.Native.Cut
end
