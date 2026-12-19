module

public import StressTensor.IsingIII.Generation.Multiplier.Basic
public import StressTensor.IsingIII.Generation.Product.Convergence

/-! Truncating the input and its image on the same record approximates
every graph pair by pairs with bounded inputs. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Product

open Filter MeasureTheory UniqueCFT.Entropy.Planar
open scoped Topology

variable {α : Type*} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] {ρ : Measure α}

/-- The truncation only tests the magnitude of the incoming vector. -/
theorem mask (x : Space m ρ) (n : ℕ) :
    RecordBound ρ m (fun ω => if ‖x.val ω‖ ≤ (n : ℝ) then 1 else 0) := by
  let f (z : ℂ) : ℝ := if ‖z‖ ≤ (n : ℝ) then 1 else 0
  have hf : Measurable f :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const measurable_const
  have hx := lpMeas.aestronglyMeasurable x
  refine ⟨⟨f ∘ hx.mk _, hf.stronglyMeasurable.comp_measurable hx.stronglyMeasurable_mk.measurable,
    ?_⟩, 1, Eventually.of_forall fun ω => ?_⟩
  · exact hx.ae_eq_mk.mono fun _ h => congrArg f h
  · split <;> simp

variable [Fact (m ≤ m₀)]

theorem mask_bound (x : Space m ρ) (n : ℕ) :
    ∀ᵐ ω ∂ρ, ‖((mask x n).op x).val ω‖ ≤ (n : ℝ) := by
  filter_upwards [(mask x n).op_smul x] with ω he
  rw [he, Pi.smul_apply']
  split
  · rwa [one_smul]
  · rw [zero_smul, norm_zero]
    exact Nat.cast_nonneg _

theorem mask_tendsto (x y : Space m ρ) :
    Tendsto (fun n => (mask x n).op y) atTop (𝓝 y) := by
  apply tendsto_subtype_rng.mpr
  refine norm_limit ?_ ((Lp.memLp y.val).integrable_norm_pow (p := 2) (by decide)) ?_
  · filter_upwards [ae_all_iff.mpr fun n => (mask x n).op_smul y] with ω h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x.val ω‖)]
      with n hn
    exact ((h n).trans (by simp only [Pi.smul_apply', ite_eq_left hn, one_smul])).symm
  · intro n
    filter_upwards [(mask x n).op_smul y] with ω he
    change ‖((mask x n).op y).val ω - y.val ω‖ ^ 2 ≤ ‖y.val ω‖ ^ 2
    rw [he, Pi.smul_apply']
    split
    · simp only [one_smul, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [zero_smul, zero_sub, norm_neg]

theorem graph_of_bounded {P : Space m ρ →L[ℂ] Space m ρ} {q : α → ℝ}
    (h : ∀ x y : Space m ρ, (∃ D : ℝ, ∀ᵐ ω ∂ρ, ‖x.val ω‖ ≤ D) →
      y.val =ᵐ[ρ] (fun ω => q ω • x.val ω) →
      (P y).val =ᵐ[ρ] (fun ω => q ω • (P x).val ω)) :
    Multiplier.Graph P q := by
  intro x y he
  refine graph_closed ((continuous_subtypeVal.tendsto _).comp
    ((P.continuous.tendsto x).comp (mask_tendsto x x)))
    ((continuous_subtypeVal.tendsto _).comp
    ((P.continuous.tendsto y).comp (mask_tendsto x y))) ?_
  intro n
  apply h ((mask x n).op x) ((mask x n).op y) ⟨n, mask_bound x n⟩
  filter_upwards [he, (mask x n).op_smul y, (mask x n).op_smul x] with ω hω hy hx
  rw [hy, Pi.smul_apply', hx, Pi.smul_apply', hω, smul_comm]

end StressTensor.IsingIII.Generation.Product
end
