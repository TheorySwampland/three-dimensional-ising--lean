module

public import UniqueCFT.Model.Report.Null.Compare
public import UniqueCFT.Lattice.Report.ReachDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Averaging a uniform normalized conditional covariance and
controlling the polynomial weight in front of the exploration cost. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (Ambient)
open scoped Classical RealInnerProductSpace Topology

theorem defect_decay (d : ℕ) :
    Tendsto (fun k : ℕ => (1+(k:ℝ))^d * Reach.budget (k/2) (box (2*k)) (box (2*k)))
      atTop (𝓝 0) := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt (d+3) (by norm_num : (1:ℝ) < 2)).const_mul
    ((2:ℝ)^d * 216*2^6*2^3)
  rw [mul_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => mul_nonneg (by positivity)
    (Reach.budget_nonneg _ _ _)) ?_ ht
  filter_upwards [eventually_ge_atTop 5] with k hk
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h₁ : (1+(k:ℝ))^d ≤ (2*k:ℝ)^d :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hk']) _
  have h₂ := Reach.box_budget (by omega : k/2 + 5 ≤ 2*k)
  have h₃ : (2:ℝ)^(k/2+6) ≤ 2^(k+6) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hv := h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₃ (by norm_num)) (by positivity))
  refine (mul_le_mul h₁ hv (Reach.budget_nonneg _ _ _) (by positivity)).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow,mul_pow,pow_add,pow_add,two_mul k,pow_add]
  field_simp

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Kernel A} {μ : FieldLaw} {R D : ℝ} {S : Finset Site}

theorem finite_defect (hL : Local K R) (a : A) (u G : Ambient μ)
    (h : ∀ x, |(∫ X, u X * G X * Lift.record K S x X ∂μ.toMeasure) / Projection.mass μ K S x -
      Projection.mean μ K S x u * Projection.mean μ K S x G| ≤ D) :
    |⟪u,G⟫ - ⟪readField μ hL a S (fun x => Projection.mean μ K S x G),u⟫| ≤ D := by
  let _ : Nonempty A := ⟨a⟩
  let _ : TopologicalSpace A := ⊥
  let _ : DiscreteTopology A := ⟨rfl⟩
  let F := fun X => u X * G X
  have ht : Integrable F μ.toMeasure := (Lp.memLp u).integrable_mul (Lp.memLp G)
  have he : ⟪u,G⟫ = ∫ x, finiteMean μ K S F x ∂table μ hL := by
    rw [finiteMean_integral hL a S ht,L2.inner_def]
    simp only [Real.inner_apply,F]
  have h₁ := integrable_reading (table μ hL) (finiteMean_reads μ K S F).continuous
  have h₂ : Integrable (fun x => Projection.mean μ K S x u * Projection.mean μ K S x G)
      (table μ hL) := integrable_reading _
    ((reads_mean μ K S u).continuous.mul (reads_mean μ K S G).continuous)
  rw [he,table_mean_pair hL a (reads_mean μ K S G),←integral_sub h₁ h₂,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (μ := table μ hL) D) ?_).trans_eq (by simp)
  exact .of_forall fun x => by rw [Real.norm_eq_abs]; exact h x

end UniqueCFT.Report.Null
end
