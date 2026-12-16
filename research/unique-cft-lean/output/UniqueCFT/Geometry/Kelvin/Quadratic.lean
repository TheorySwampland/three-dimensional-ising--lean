module

public import UniqueCFT.Geometry.Kelvin
public import Mathlib.Analysis.Complex.Isometry

/-! Two-sided quadratic control at a single crossing. In the strict
version the region is between two tangent disks of different sizes.
No choice of boundary parametrization is needed after inversion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Kelvin

open Set Filter
open scoped Topology ComplexConjugate

def dot (n z : ℂ) := (conj n * z).re

theorem dot_bound (n z : ℂ) : |dot n z| ≤ ‖n‖ * ‖z‖ := by
  simpa only [dot,norm_mul,Complex.norm_conj] using Complex.abs_re_le_norm (conj n * z)

theorem dot_I (z : ℂ) : dot Complex.I z = z.im := by
  simp [dot,Complex.mul_re]

theorem dot_add (n z w : ℂ) : dot n (z+w) = dot n z + dot n w := by
  rw [dot,mul_add,Complex.add_re]
  rfl

theorem dot_sub (n z w : ℂ) : dot n (z-w) = dot n z - dot n w := by
  rw [dot,mul_sub,Complex.sub_re]
  rfl

theorem dot_smul (n : ℂ) (s : ℝ) (z : ℂ) : dot n (s • z) = s * dot n z := by
  rw [dot,mul_smul_comm,Complex.smul_re,smul_eq_mul]
  rfl

structure QuadraticAt (B : Set ℂ) (p n : ℂ) (K : ℝ) : Prop where
  unit : ‖n‖ = 1
  nonneg : 0 ≤ K
  bounds : ∀ᶠ z in 𝓝 p, (dot n (z-p) < -K*‖z-p‖^2 → z ∈ B) ∧
    (z ∈ B → dot n (z-p) < K*‖z-p‖^2)

structure ConvexAt (B : Set ℂ) (p n : ℂ) : Prop where
  unit : ‖n‖ = 1
  bounds : ∃ k K : ℝ, 0 < k ∧ k ≤ K ∧ ∀ᶠ z in 𝓝 p,
    (dot n (z-p) < -K*‖z-p‖^2 → z ∈ B) ∧
    (z ∈ B → dot n (z-p) < -k*‖z-p‖^2)

variable {B U : Set ℂ} {p n : ℂ} {K : ℝ}

theorem QuadraticAt.inter (h : QuadraticAt B p n K) (hu : U ∈ 𝓝 p) :
    QuadraticAt (B ∩ U) p n K := by
  refine ⟨h.unit,h.nonneg,?_⟩
  filter_upwards [h.bounds,hu] with z hz hu
  exact ⟨fun hd => ⟨hz.1 hd,hu⟩,fun hb => hz.2 hb.1⟩

theorem ConvexAt.congr (h : ConvexAt B p n) (hu : ∀ᶠ z in 𝓝 p, z ∈ B ↔ z ∈ U) :
    ConvexAt U p n := by
  obtain ⟨k,K,hk,hK,hb⟩ := h.bounds
  refine ⟨h.unit,k,K,hk,hK,?_⟩
  filter_upwards [hb,hu] with z hz hu
  rwa [← hu]

def straight (n : ℂ) (hn : ‖n‖ = 1) : Circle :=
  ⟨Complex.I * conj n, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_mul,Complex.norm_I,Complex.norm_conj,hn,one_mul])⟩

theorem straight_im (hn : ‖n‖ = 1) (z : ℂ) :
    (rotation (straight n hn) z).im = dot n z := by
  change (Complex.I * conj n * z).im = _
  rw [mul_assoc,Complex.I_mul_im]
  rfl

theorem ConvexAt.standard (h : ConvexAt B p n) :
    ConvexAt ((fun z => p + (rotation (straight n h.unit)).symm z) ⁻¹' B) 0 Complex.I := by
  let R := rotation (straight n h.unit)
  have ht : Tendsto (fun z => p + R.symm z) (𝓝 0) (𝓝 p) :=
    (continuous_const.add R.symm.continuous).tendsto' _ _ (by simp)
  obtain ⟨k,K,hk,hK,hb⟩ := h.bounds
  refine ⟨Complex.norm_I,k,K,hk,hK,?_⟩
  filter_upwards [ht.eventually hb] with z hz
  have hn : dot n (R.symm z) = z.im := by
    rw [← straight_im h.unit]
    exact congrArg Complex.im (R.apply_symm_apply z)
  rw [add_sub_cancel_left,hn,R.symm.norm_map] at hz
  simp only [dot_I,sub_zero]
  exact hz

end UniqueCFT.Geometry.Kelvin
end
