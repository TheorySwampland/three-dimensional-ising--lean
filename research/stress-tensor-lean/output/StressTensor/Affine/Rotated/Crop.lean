module

public import StressTensor.Affine.Rotated.Shrink
import UniqueCFT.Lattice.Fusion.Leg.Regular

/-! The rotated cube of physical half-width M contains the axial cube of
half-width M/2 and is contained in the axial cube of half-width 2M.
Consequently it is a valid small window even when translated. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated.Frame

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size)
open UniqueCFT.Observation (L2Bound integral_abs_le_of_sq)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open Locality (Window)

variable {s M : ℕ} (f : Frame s) {x : Site} {R : ℝ}

abbrev cube (M : ℕ) (x : Site) := translate x (domain f.U 0 s (2*M) M)

theorem cube_outer (hs : 0 < s) {i : Site} (hi : i ∈ f.cube M x) :
    (latticeRadius (i-x):ℝ) ≤ 2*((s:ℝ)*M) := by
  have hm := (mem_domain.mp (mem_translate.mp hi)).1
  rw [Local.Grid.mem_box hs, UniqueCFT.Fusion.scaled_norm (Local.Grid.mesh_pos s),
    Local.Grid.mesh_eq s hs, inv_mul_le_iff₀ (by positivity : (0:ℝ)<s)] at hm
  push_cast at hm
  linarith

theorem cube_window (hs : 0 < s) (x : Site) (M : ℕ) :
    Window (f.cube M x) x ((s:ℝ)*M/2) := by
  constructor
  · intro i hi
    have hL : ‖(0:Point 2)‖ + 2*(M:ℝ) ≤ (↑(2*M:ℕ):ℝ) := by
      simp only [norm_zero,zero_add,Nat.cast_mul,Nat.cast_ofNat,le_refl]
    rw [cube,mem_translate,domain_iff f.orthogonal hs hL,coord,sub_zero]
    apply (norm_mulVec (transpose_orthogonal f.orthogonal) _).trans
    rw [UniqueCFT.Fusion.scaled_norm (Local.Grid.mesh_pos s), Local.Grid.mesh_eq s hs,
      mul_left_comm, inv_mul_le_iff₀ (by positivity : (0:ℝ)<s)]
    linarith
  intro i hi
  linarith only [f.cube_outer hs hi, Nat.cast_nonneg (α := ℝ) (latticeRadius (i-x))]

theorem cube_subset (hs : 0 < s) (hR : 0 ≤ R) (hm : (s:ℝ)*M ≤ R/16)
    (hx : x ∈ innerBox R) : f.cube M x ⊆ outerBox R :=
  fun _ hi => (outer_window hR hx).inside _ (by linarith [f.cube_outer hs hi])

theorem crop_moment (ν : CriticalState) (A : Tensor) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℕ in atTop, ∀ R : ℝ, ∀ M : ℕ, 4 ≤ M → (s:ℝ)*M ≤ R/16 →
      ∀ (f : Frame s) (x : Site), x ∈ innerBox R →
        L2Bound ν.val.toMeasure
          (fun σ => f.anchored ν (outerBox R) x A σ - f.cropped ν A M x σ)
          (B * (M:ℝ)^(-(N:ℝ))) := by
  obtain ⟨B,hB,hb⟩ := Locality.estimates ν A one_pos one_pos N (Nat.cast_nonneg _)
  refine ⟨B / (2:ℝ)^(-(N:ℝ)),by positivity,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with s hb' hs R M hM hm f x hx
  have hp : 0 < (s:ℝ) := by positivity
  have hM' : (4:ℝ) ≤ M := by exact_mod_cast hM
  have h₁ : (s:ℝ) ≤ s*M/2 := by nlinarith
  have hR : 0 ≤ R := by linarith
  have hh := f.shrink hs hb'.2 (f.cube_subset hs hR hm hx)
    (outer_window hR hx) (f.cube_window hs x M) h₁ (by linarith)
  rw [show (s:ℝ)*M/2/s = (M:ℝ)/2 by field_simp,
    Real.div_rpow (by positivity) (by positivity), ← mul_div_assoc, ← div_mul_eq_mul_div] at hh
  exact hh

variable {ν : CriticalState} {A : Tensor} {K B : ℝ} {T : Finset Site}
  {G : SpinConfiguration → ℝ} (ρ : RealTest)

theorem crop_le (hs : 0 < s) (hR : 1 ≤ R) (hK : 0 ≤ K) (he : Exterior ν K R)
    (hT : Outside R T) (hG : SpinLocal T G) (hm : (s:ℝ)*M ≤ R/16)
    (hB : 0 ≤ B) (hb : ∀ x ∈ innerBox R,
      L2Bound ν.val.toMeasure (fun σ => f.anchored ν (outerBox R) x A σ -
        f.cropped ν A M x σ) B) :
    |f.full ν A ρ R G - f.cut ν A ρ R G M| ≤
      cost ρ K * (R / s)^3 * B * size ν G := by
  have hl (x : Site) (_ : x ∈ innerBox R) := f.anchored_local ν (outerBox R) x A
  have hl' (x : Site) (hx : x ∈ innerBox R) :
      SpinLocal (outerBox R) (f.cropped ν A M x) :=
    (f.anchored_local ν _ x A).mono (f.cube_subset hs (zero_le_one.trans hR) hm hx)
  rw [full, cut, probe_sub ρ hG hl hl']
  refine probe_le ρ hR hK he hT hG (fun x hx => (hl x hx).sub (hl' x hx)) hB fun x hx => ?_
  have h := hb x hx
  exact integral_abs_le_of_sq h.memLp h.nonneg h.integral_le

end StressTensor.Affine.Rotated.Frame
end
