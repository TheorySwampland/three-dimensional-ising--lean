module

public import UniqueCFT.Lattice.Report.Collar.Sampling
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Almost-sure convergence of the finite response probabilities suffices
for strong convergence of their projected likelihood ratios. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter
open Entropy.Transfer (Draw tendsto_of_sq_zero)
open UniqueCFT.Transfer (Copies)
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Dominated convergence with varying microscopic alphabets. -/
theorem projected_converges [IsFiniteMeasure μ] {X Y : ℕ → Type*}
    [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)] {T : ∀ n, X n → Y n → ℝ}
    (D : ∀ n, Draw μ (T n)) (F : ∀ n, X n → Y n → ℝ)
    {f : Ω → ℝ} {C : ℝ} (hC : ∀ᶠ n in atTop, ∀ x y, |F n x y| ≤ C)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ((D n).left ω) ((D n).right ω)) atTop (𝓝 (f ω))) :
    ∃ v : Lp ℝ 2 μ, Tendsto (fun n => (D n).lift (F n)) atTop (𝓝 v) ∧ v =ᵐ[μ] f := by
  let u (n : ℕ) (ω : Ω) := F n ((D n).left ω) ((D n).right ω)
  have hm (n : ℕ) : AEStronglyMeasurable (u n) μ := ((D n).measurable (F n)).aestronglyMeasurable
  have hfm := aestronglyMeasurable_of_tendsto_ae atTop hm ht
  have hf : ∀ᵐ ω ∂μ, |f ω| ≤ C := by
    filter_upwards [ht] with ω hω
    exact le_of_tendsto hω.abs (hC.mono fun n hn => hn _ _)
  have hf2 : MemLp f 2 μ := MemLp.of_bound hfm C (by simpa only [Real.norm_eq_abs] using hf)
  refine ⟨hf2.toLp f, ?_, hf2.coeFn_toLp⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_sq_zero ?_ (fun _ => dist_nonneg)
  have hd := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun n ω => (u n ω - f ω) ^ 2) (f := fun _ => (0 : ℝ))
    (fun _ => (C+C)^2) (Eventually.of_forall fun n => ((hm n).sub hfm).pow 2)
    (by
      filter_upwards [hC] with n hn
      filter_upwards [hf] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr ((abs_sub _ _).trans
        ((add_le_add (hn _ _) hω).trans (le_abs_self _))))
    (integrable_const _)
    (by
      filter_upwards [ht] with ω hω
      simpa using (hω.sub_const (f ω)).pow 2)
  simp only [integral_zero] at hd
  refine hd.congr fun n => ?_
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub ((D n).lift (F n)) (hf2.toLp f), (D n).lift_ae (F n),
    hf2.coeFn_toLp] with ω h h₁ h₂
  simp only [h, Pi.sub_apply, h₁, h₂, Real.inner_apply, sq, u]

variable [IsProbabilityMeasure μ] {ν : CriticalState} {Z : Copies μ ν}
    {U V : Type*} [Fintype U] [Fintype V]
    {P : ℕ → Instrument U} {Q : ℕ → Instrument V}

namespace Stable

def value (p : Stable ν Z P Q) (ω : Ω) : ℝ :=
  ∑ z : U × V, p.left ω z.1 * p.right ω z.2 * p.table z

theorem projection_limit (p : Stable ν Z P Q) (S T : ℕ → Finset Site)
    {C : ℝ} (hb : ∀ᶠ n in atTop, ∀ z, |Report.kernel ν (S n) (T n) z| ≤ C)
    (hs : ∀ᶠ n in atTop, (P n).sites ⊆ S n ∧ (Q n).sites ⊆ T n) :
    ∃ v : Lp ℝ 2 μ, Tendsto
      (fun n => (Z.draw ν S T n).lift (projected ν (P n) (Q n) (S n) (T n)))
        atTop (𝓝 v) ∧ v =ᵐ[μ] p.value := by
  refine projected_converges (Z.draw ν S T)
    (fun n => projected ν (P n) (Q n) (S n) (T n)) (C := C) ?_ ?_
  · filter_upwards [hb, hs] with n hn hr
    exact projected_le ν (P n) (Q n) hr.1 hr.2 hn
  · filter_upwards [p.left_limit, p.right_limit] with ω hx hy
    have ht := tendsto_finsetSum (Finset.univ : Finset (U × V))
      fun z _ => ((hx z.1).mul (hy z.2)).mul (p.table_limit z)
    refine ht.congr' ?_
    filter_upwards [hs] with n hn
    exact (projected_read ν (P n) (Q n) hn.1 hn.2
      (Z.sample n ω).1 (Z.sample n ω).2).symm

end Stable

end UniqueCFT.Report.Collar
end
