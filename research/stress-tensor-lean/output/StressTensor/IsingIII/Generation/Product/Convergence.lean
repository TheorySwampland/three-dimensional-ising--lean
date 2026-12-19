module

public import UniqueCFT.Conformal.Domain.PlaneTruncate
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Closure and approximation of multiplication graphs in the ambient
complex L². All equalities are modulo the original measure. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Product

open Filter MeasureTheory
open UniqueCFT.Diamond.Domain.Magnetic
open scoped Topology

variable {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {f g : ℕ → Lp ℂ 2 ρ} {x y : Lp ℂ 2 ρ}

/-- A pointwise limit of a convergent L² sequence identifies its representative. -/
theorem limit_ae (hf : Tendsto f atTop (𝓝 x)) {v : α → ℂ}
    (hv : ∀ᵐ ω ∂ρ, Tendsto (fun n => f n ω) atTop (𝓝 (v ω))) :
    x =ᵐ[ρ] v := by
  obtain ⟨s, hs, he⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  filter_upwards [he, hv] with ω ht h
  exact tendsto_nhds_unique ht (h.comp hs.tendsto_atTop)

/-- The graph is closed even when the multiplier has no global bound. -/
theorem graph_closed (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y))
    {q : α → ℝ} (he : ∀ n, g n =ᵐ[ρ] fun ω => q ω • f n ω) :
    y =ᵐ[ρ] fun ω => q ω • x ω := by
  obtain ⟨s, hs, h⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  refine limit_ae (hg.comp hs.tendsto_atTop) ?_
  filter_upwards [h, ae_all_iff.mpr he] with ω ho eq
  exact (ho.const_smul (q ω)).congr fun n => (eq _).symm

/-- An integrable bound on the squared errors upgrades pointwise
convergence to convergence of the vectors. -/
theorem norm_limit (ht : ∀ᵐ ω ∂ρ, Tendsto (fun n => f n ω) atTop (𝓝 (x ω)))
    {b : α → ℝ} (hb : Integrable b ρ)
    (h : ∀ n, ∀ᵐ ω ∂ρ, ‖f n ω - x ω‖ ^ 2 ≤ b ω) : Tendsto f atTop (𝓝 x) := by
  let e (n : ℕ) (ω : α) := ‖(f n - x) ω‖ ^ 2
  have hm (n : ℕ) : AEStronglyMeasurable (e n) ρ :=
    ((Lp.memLp (f n - x)).integrable_norm_pow (p := 2) (by decide)).aestronglyMeasurable
  have hd (n : ℕ) : ∀ᵐ ω ∂ρ, ‖e n ω‖ ≤ b ω := by
    filter_upwards [Lp.coeFn_sub (f n) x, h n] with ω he hω
    unfold e
    rw [Real.norm_of_nonneg (sq_nonneg _), he, Pi.sub_apply]
    exact hω
  have he : ∀ᵐ ω ∂ρ, Tendsto (fun n => e n ω) atTop (𝓝 0) := by
    filter_upwards [ht, ae_all_iff.mpr (fun n => Lp.coeFn_sub (f n) x)] with ω hω hh
    have hl := ((hω.sub_const (x ω)).norm).pow 2
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hl
    exact hl.congr fun n => by
      unfold e
      rw [hh n, Pi.sub_apply]
  have hl := tendsto_integral_of_dominated_convergence (F := e) (f := fun _ => 0) b hm hb hd he
  rw [integral_zero] at hl
  have hs := hl.sqrt
  rw [Real.sqrt_zero] at hs
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (hs.congr fun n => ?_)
  unfold e
  rw [← Plane.norm_sq (f n - x), Real.sqrt_sq (norm_nonneg _)]

end StressTensor.IsingIII.Generation.Product
end
