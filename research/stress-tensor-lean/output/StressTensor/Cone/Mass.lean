module

public import StressTensor.Color.Local
public import StressTensor.Route.Polynomial.Regular.Window
public import UniqueCFT.Field.TestWindow
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Positive unit-mass product probes localize integrals without
requiring any control of the kernel near collisions. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter MeasureTheory UniqueCFT UniqueCFT.Sampling StressTensor.Orbit
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {n : ℕ} {s R : ℝ} {x : Config 2 n} {f : Fin n → RealTest}

theorem mass_estimate {α : Type*} [MeasurableSpace α] {m : Measure α} {w F : α → ℝ} {c ε : ℝ}
    (hw : ∀ z, 0 ≤ w z) (hm : (∫ z, w z ∂m) = 1)
    (hi : Integrable (fun z => w z * F z) m) (hb : ∀ z, w z ≠ 0 → |F z - c| ≤ ε) :
    |(∫ z, w z * F z ∂m) - c| ≤ ε := by
  have hw' := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have he : (∫ z, w z * (F z - c) ∂m) = (∫ z, w z * F z ∂m) - c := by
    simp only [mul_sub]
    rw [integral_sub hi (hw'.mul_const c),integral_mul_const,hm,one_mul]
  have hh : ∀ᵐ z ∂m, ‖w z * (F z - c)‖ ≤ w z * ε := by
    refine .of_forall fun z => ?_
    rw [norm_mul,Real.norm_of_nonneg (hw z),Real.norm_eq_abs]
    by_cases h : w z = 0
    · simp only [h,zero_mul,le_refl]
    exact mul_le_mul_of_nonneg_left (hb z h) (hw z)
  have h := norm_integral_le_of_norm_le (hw'.mul_const ε) hh
  rwa [Real.norm_eq_abs,he,integral_mul_const,hm,one_mul] at h

theorem bump_nonneg (r : Seed) (hs : 0 < s) (x y : Point 2) : 0 ≤ bump r s hs x y :=
  mul_nonneg (pow_nonneg (inv_pos.mpr hs).le _) (r.nonneg _)

theorem bump_mass (r : Seed) (hs : 0 < s) (x : Point 2) : (∫ y, bump r s hs x y) = 1 := by
  have he := integral_bump_displacement r s hs x le_rfl (fun _ => 1)
  simp only [mul_one,seed_mass] at he
  refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm he
  intro y hy
  by_contra h
  apply hy
  rw [Metric.mem_closedBall,dist_zero_right,add_comm ‖x‖ s]
  exact (show ‖y‖ ≤ ‖y-x‖ + ‖x‖ by simpa only [sub_add_cancel] using norm_add_le (y-x) x).trans
    (add_le_add (bump_support r s hs x y h) le_rfl)

theorem prod_mass (hf : ∀ i, (∫ y, f i y) = 1) : (∫ z, productWeight f z) = 1 := by
  unfold productWeight
  rw [integral_fintype_prod_volume_eq_prod]
  simp only [hf,Finset.prod_const_one]

theorem local_prod_mass (hf : ∀ i, (∫ y, f i y) = 1)
    (hb : ∀ i y, f i y ≠ 0 → ‖y‖ ≤ R) :
    (∫ z, productWeight f z ∂configurationVolume R n) = 1 := by
  have hi (i : Fin n) : (∫ y, f i y ∂localVolume R) = 1 := by
    refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_) (hf i)
    intro y hy
    by_contra h
    exact hy (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hb i y h))
  unfold productWeight configurationVolume
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin n => localVolume R)
    (fun i y => f i y)]
  simp only [hi,Finset.prod_const_one]

theorem bump_product_dist (r : Seed) (hs : 0 < s) {z : Config 2 n}
    (h : productWeight (fun i => bump r s hs (x i)) z ≠ 0) : dist z x ≤ s := by
  apply (dist_pi_le_iff hs.le).mpr
  intro i
  rw [dist_eq_norm]
  exact bump_support r s hs _ _ (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i))

end StressTensor.Cone
end
