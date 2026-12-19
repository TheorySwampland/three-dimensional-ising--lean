module

public import StressTensor.IsingIII.WardCharge.Conformal.Action
import StressTensor.Primary.Span
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Tactic.Ring

/-! Subtract the same constant from every cutoff germ. The change is a
multiple of a single total charge and of the global conformal action. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory Metric QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

variable {k m : ℕ} {x : Config 2 k} {y : Config 2 m} {χ φ : RealTest} {K : MixedKernel}

/-- One compact cutoff is identically one near all insertions. -/
theorem total_cutoff (x : Config 2 k) (y : Config 2 m) :
    ∃ φ : RealTest, HasCompactSupport (φ : Point 2 → ℝ) ∧
      (∀ i, (φ : Point 2 → ℝ) =ᶠ[𝓝 (x i)] fun _ => 1) ∧
      (∀ j, (φ : Point 2 → ℝ) =ᶠ[𝓝 (y j)] fun _ => 1) := by
  let R := max ‖x‖ ‖y‖ + 1
  have hr : max ‖x‖ ‖y‖ < R := lt_add_one _
  have hR : 0 < R := ((norm_nonneg x).trans (le_max_left _ _)).trans_lt hr
  let b : ContDiffBump (0 : Point 2) := ⟨R, R + 1, hR, lt_add_one _⟩
  let φ : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  have h (u : Point 2) (hu : ‖u‖ < R) : (φ : Point 2 → ℝ) =ᶠ[𝓝 u] fun _ => 1 := by
    filter_upwards [(continuous_norm.tendsto u).eventually_lt_const hu] with v hv
    exact b.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hv.le)
  exact ⟨φ, b.hasCompactSupport,
    fun i => h _ (((norm_le_pi_norm x i).trans (le_max_left _ _)).trans_lt hr),
    fun j => h _ (((norm_le_pi_norm y j).trans (le_max_right _ _)).trans_lt hr)⟩

private theorem constant_sub (hx : ConstantNear χ x) (hφ : ConstantNear φ x) (a : ℝ) :
    ConstantNear (χ - a • φ) x := by
  intro i
  obtain ⟨b, hb⟩ := hx i
  obtain ⟨c, hc⟩ := hφ i
  refine ⟨b - a * c, ?_⟩
  filter_upwards [hb, hc] with u hu hv
  change χ u - a * φ u = _
  rw [hu, hv]

theorem window_sub_smul (g : Generator) (χ φ : RealTest) (a : ℝ) (u : Point 2) :
    strainWindow g (χ - a • φ) u = strainWindow g χ u - a • strainWindow g φ u := by
  ext i j
  simp only [strainWindow, Matrix.of_apply, partialTest, map_sub, map_smul,
    sub_apply, smul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem charge_sub_smul {g : Generator} {A : Fin k → Tensor}
    (hi : Integrable (integrand K x y A g χ) volume)
    (hj : Integrable (integrand K x y A g φ) volume) (a : ℝ) :
    charge K x y A g (χ - a • φ) = charge K x y A g χ - a * charge K x y A g φ := by
  have h (u : Point 2) : integrand K x y A g (χ - a • φ) u =
      integrand K x y A g χ u - a * integrand K x y A g φ u := by
    change Primary.head K x y A u (strainWindow g (χ - a • φ) u) = _
    rw [window_sub_smul, Primary.head_sub, Primary.head_smul]
    rfl
  simp only [charge, h, integral_sub hi (hj.const_mul a), integral_const_mul]

theorem localAction_sub_smul (Δ : ℝ) (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (g : Generator) (χ φ : RealTest) (a : ℝ) :
    localAction Δ K x y A g (χ - a • φ) =
      localAction Δ K x y A g χ - a * localAction Δ K x y A g φ := by
  have hd : drift g (χ - a • φ) (x,y) = drift g χ (x,y) - a • drift g φ (x,y) := by
    apply Prod.ext <;> funext i <;>
      simp [drift, sub_smul, smul_eq_mul, mul_smul]
  have hsum {n : ℕ} (z : Config 2 n) (w : Fin n → ℝ) :
      (∑ i, (χ - a • φ) (z i) * w i) =
        (∑ i, χ (z i) * w i) - a * ∑ i, φ (z i) * w i := by
    simp only [sub_apply, smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_assoc]
  simp only [localAction, hd, map_sub, map_smul, smul_eq_mul, potential, weight]
  rw [hsum x (fun i => dilation g (x i)), hsum y (fun j => dilation g (y j)),
    hsum x (fun i => K k m x y (spinAt g x A i))]
  ring

/-- Subtracting a total cutoff preserves all constant germs, shifted by
the same scalar. Only the two original integrands need be integrated. -/
theorem subtract_total (hK : IsSmoothOffDiagonal K) (hs : IsSeparated x y)
    (hc : HasCompactSupport (χ : Point 2 → ℝ)) (hx : ConstantNear χ x) (hy : ConstantNear χ y)
    (A : Fin k → Tensor) (g : Generator) (Δ a : ℝ) :
    ∃ φ : RealTest, HasCompactSupport (φ : Point 2 → ℝ) ∧
      (∀ i, (φ : Point 2 → ℝ) =ᶠ[𝓝 (x i)] fun _ => 1) ∧
      (∀ j, (φ : Point 2 → ℝ) =ᶠ[𝓝 (y j)] fun _ => 1) ∧
      HasCompactSupport ((χ - a • φ : RealTest) : Point 2 → ℝ) ∧
      ConstantNear (χ - a • φ) x ∧ ConstantNear (χ - a • φ) y ∧
      charge K x y A g (χ - a • φ) = charge K x y A g χ - a * charge K x y A g φ ∧
      localAction Δ K x y A g (χ - a • φ) =
        localAction Δ K x y A g χ - a * globalAction Δ K g x y A := by
  obtain ⟨φ, hφ, hφx, hφy⟩ := total_cutoff x y
  have h₁ : ConstantNear φ x := fun i => ⟨1, hφx i⟩
  have h₂ : ConstantNear φ y := fun j => ⟨1, hφy j⟩
  refine ⟨φ, hφ, hφx, hφy, hc.sub (hφ.mul_left (f := fun _ => a)),
    constant_sub hx h₁ a, constant_sub hy h₂ a, ?_, ?_⟩
  · exact charge_sub_smul
      (integrand_integrable hK (window_test g hc) (separated_window hs hx hy g) A)
      (integrand_integrable hK (window_test g hφ) (separated_window hs h₁ h₂ g) A) a
  · rw [localAction_sub_smul, localAction_global (χ := φ) Δ K A g
      (fun i => (hφx i).eq_of_nhds) (fun j => (hφy j).eq_of_nhds)]

end StressTensor.IsingIII.WardCharge.Conformal
end
