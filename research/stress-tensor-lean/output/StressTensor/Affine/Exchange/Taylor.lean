module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Ward
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Taylor expansion of the scalar test in lattice coordinates. The
linear term is odd under inversion around the expansion center. The
constants are uniform in the center, mesh, and grid offset. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped ContDiff

structure WindowBound (ρ : Point 2 → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  value : ∀ x, |ρ x| ≤ C
  slope : ∀ x, ‖fderiv ℝ ρ x‖ ≤ C
  remainder : ∀ x y, |ρ x - ρ y - fderiv ℝ ρ y (x-y)| ≤ C * ‖x-y‖ ^ 2

variable {ρ : Point 2 → ℝ} {C B : ℝ}

theorem WindowBound.mono (h : WindowBound ρ C) (hc : C ≤ B) : WindowBound ρ B :=
  ⟨h.nonneg.trans hc, fun x => (h.value x).trans hc, fun x => (h.slope x).trans hc,
    fun x y => (h.remainder x y).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩

theorem window_bound (hc : HasCompactSupport ρ) (hs : ContDiff ℝ ∞ ρ) :
    ∃ C : ℝ, WindowBound ρ C := by
  obtain ⟨h₀, h₁⟩ := contDiff_infty_iff_fderiv.mp hs
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hs.continuous
  obtain ⟨B, hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous h₁.continuous
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ) h₁ (by simp)
  let C := max A (max B (L : ℝ))
  have hAC : A ≤ C := le_max_left _ _
  have hBC : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hLC : (L : ℝ) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hc' : 0 ≤ C := (norm_nonneg _).trans ((hA 0).trans hAC)
  refine ⟨C, hc', fun x => ?_, fun x => (hB x).trans hBC, fun x y => ?_⟩
  · simpa only [Real.norm_eq_abs] using (hA x).trans hAC
  have hdiff (z : Point 2) : ‖fderiv ℝ ρ z - fderiv ℝ ρ y‖ ≤ C * ‖z-y‖ :=
    (hL.norm_sub_le z y).trans (mul_le_mul_of_nonneg_right hLC (norm_nonneg _))
  rw [← Real.norm_eq_abs, sq, ← mul_assoc]
  refine (convex_closedBall y ‖x - y‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun t _ => h₀ t) ?_ (Metric.mem_closedBall_self (norm_nonneg _))
    (by rw [Metric.mem_closedBall, dist_eq_norm])
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  exact (hdiff z).trans (mul_le_mul_of_nonneg_left hz hc')

theorem tensor_window_bound {H : Point 2 → Tensor} (h : IsTensorTest H) :
    ∃ C : ℝ, ∀ i j, WindowBound (fun x => H x i j) C := by
  have he (i j : Fin 3) : ∃ C : ℝ, WindowBound (fun x => H x i j) C :=
    window_bound (h.1.comp_left (g := fun A : Tensor => A i j) rfl) (h.2.2 i j)
  choose c hc using he
  obtain ⟨B,hB⟩ := (Set.finite_range (fun p : Fin 3 × Fin 3 => c p.1 p.2)).bddAbove
  exact ⟨B, fun i j => (hc i j).mono (hB (Set.mem_range_self (i,j)))⟩

/-- The dimensionless row displacement d=(x-y)/s. -/
def offset (s : ℝ) (x y : Site) : Point 2 := latticePoint s⁻¹ (x-y)

/-- The coefficient of s/R in a column expansion. -/
def first (ρ : Point 2 → ℝ) (s R : ℝ) (x y : Site) : ℝ :=
  fderiv ℝ ρ (latticePoint R⁻¹ y) (offset s x y)

def remainder (ρ : Point 2 → ℝ) (s R : ℝ) (x y : Site) : ℝ :=
  ρ (latticePoint R⁻¹ x) - ρ (latticePoint R⁻¹ y) - s/R * first ρ s R x y

theorem first_odd (ρ : Point 2 → ℝ) (s R : ℝ) (x y : Site) :
    first ρ s R (y + (y-x)) y = -first ρ s R x y := by
  have he : offset s (y + (y-x)) y = -offset s x y := by
    ext i
    simp only [offset, latticePoint, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Int.cast_sub, Int.cast_add]
    ring
  rw [first, he, map_neg]
  rfl

theorem WindowBound.first_le (h : WindowBound ρ C) (s R : ℝ) (x y : Site) :
    |first ρ s R x y| ≤ C * ‖offset s x y‖ :=
  (fderiv ℝ ρ (latticePoint R⁻¹ y)).le_of_opNorm_le (h.slope _) _

theorem offset_scale {s : ℝ} (hs : 0 < s) (R : ℝ) (x y : Site) :
    latticePoint R⁻¹ x - latticePoint R⁻¹ y = (s / R) • offset s x y := by
  ext i
  simp only [offset, latticePoint, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_sub, div_eq_mul_inv]
  rw [mul_assoc s, mul_left_comm s, mul_inv_cancel_left₀ hs.ne', mul_sub]

theorem WindowBound.remainder_le (h : WindowBound ρ C) {s : ℝ} (hs : 0 < s)
    (R : ℝ) (x y : Site) :
    |Exchange.remainder ρ s R x y| ≤ C * (s/R)^2 * ‖offset s x y‖^2 := by
  have h' := h.remainder (latticePoint R⁻¹ x) (latticePoint R⁻¹ y)
  rw [offset_scale hs R x y, map_smul, smul_eq_mul, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, ← mul_assoc] at h'
  exact h'

end StressTensor.Affine.Exchange
end
