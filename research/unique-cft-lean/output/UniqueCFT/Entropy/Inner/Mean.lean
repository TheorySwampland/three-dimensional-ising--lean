module

public import UniqueCFT.Entropy.Inner.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passing to an infinite opposite arm at fixed radius. Uniform one-site
bounds suffice for the orientation and angular averages. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Real

variable {S : Finset Site → ℝ} {c ε r v θ : ℝ} {w : ℝ → ℝ}

/-- Limiting angular charge from an infinitely extended opposite arm. -/
def fullCharge (S : Finset Site → ℝ) (r θ : ℝ) :=
  ⨆ n : ℕ, capCharge S r n θ

/-- Apply an angular weight to both halves of the front cap. -/
def foldedWeight (w : ℝ → ℝ) (θ : ℝ) := angleMask w 1 (capPoint 1 0 θ)

/-- Integral of the weighted angular charge at finite relative length. -/
def angleMean (S : Finset Site → ℝ) (r : ℝ) (w : ℝ → ℝ) (v : ℝ) :=
  ∫ θ in Ioo 0 π, foldedWeight w θ * capCharge S r v θ

/-- Integral of the weighted limiting charge. -/
def fullMean (S : Finset Site → ℝ) (r : ℝ) (w : ℝ → ℝ) :=
  ∫ θ in Ioo 0 π, foldedWeight w θ * fullCharge S r θ

theorem foldedWeight_eq (w : ℝ → ℝ) (hθ : θ ∈ Ioo 0 π) :
    foldedWeight w θ = w (min θ (π-θ)) := by
  rw [foldedWeight, angleMask, tipAngle_capPoint zero_lt_one _ (Ioo_subset_Icc_self hθ)]

theorem measurable_foldedWeight (hm : Mask (angleMask w) ε) :
    Measurable (foldedWeight w) :=
  (hm.at_radius 1).comp (measurable_capPoint measurable_const measurable_const measurable_id)

theorem measurable_charge (S : Finset Site → ℝ) (r v : ℝ) :
    Measurable (capCharge S r v) := by
  have h := (measurable_capCharge S r).comp (show Measurable (fun t : ℝ => (v, t)) from
    measurable_const.prodMk measurable_id)
  simpa only [Function.comp_def, Function.uncurry] using! h

theorem measurable_fullCharge (S : Finset Site → ℝ) (r : ℝ) :
    Measurable (fullCharge S r) :=
  Measurable.iSup (fun n : ℕ => measurable_charge S r n)

theorem capCharge_tendsto (h : Submodular S) (hb : SiteBound S c) (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 π) :
    Tendsto (fun v => capCharge S r v θ) atTop (𝓝 (fullCharge S r θ)) := by
  have hbdd : BddAbove (Set.range (fun n : ℕ => capCharge S r n θ)) := by
    refine ⟨r^2 * (2*c), ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (le_abs_self _).trans (capCharge_abs_le hb _ _ _)
  have hmono := capCharge_mono h hb hr hθ
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_lt_csSup (Set.range_nonempty
      (fun n : ℕ => capCharge S r n θ)) hx
    filter_upwards [eventually_ge_atTop (n : ℝ)] with t ht
    exact hn.trans_le (hmono (Nat.cast_nonneg _) ((Nat.cast_nonneg n).trans ht) ht)
  · intro x hx
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact (hmono ht (Nat.cast_nonneg _) hn).trans_lt ((le_ciSup hbdd n).trans_lt hx)

theorem integrable_charge (hb : SiteBound S c) (hm : Mask (angleMask w) ε) (r v : ℝ) :
    IntegrableOn (fun θ => foldedWeight w θ * capCharge S r v θ) (Ioo 0 π) := by
  refine Integrable.of_bound ((measurable_foldedWeight hm).mul
    (measurable_charge S r v)).aestronglyMeasurable (r^2 * (2*c)) ?_
  filter_upwards with θ
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hm.abs_le_one 1 _)).trans
    (capCharge_abs_le hb _ _ _)

theorem angleMean_abs_le (hb : SiteBound S c) (hm : Mask (angleMask w) ε)
    (r v : ℝ) : |angleMean S r w v| ≤ π * (r^2 * (2*c)) := by
  apply abs_integral_le_integral_abs.trans
  have h : (∫ θ in Ioo 0 π, |foldedWeight w θ * capCharge S r v θ|) ≤
      ∫ _ : ℝ in Ioo 0 π, r^2 * (2*c) := by
    refine integral_mono (integrable_charge hb hm r v).abs (integrable_const _) fun θ => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hm.abs_le_one 1 _)).trans
      (capCharge_abs_le hb _ _ _)
  simpa only [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left pi_pos.le,
    smul_eq_mul] using h

private theorem angleMean_converges {l : Filter ℝ} [l.IsCountablyGenerated]
    (hb : SiteBound S c) (hm : Mask (angleMask w) ε) {f : ℝ → ℝ}
    (ht : ∀ θ ∈ Ioo 0 π, Tendsto (fun v => capCharge S r v θ) l (𝓝 (f θ))) :
    Tendsto (angleMean S r w) l (𝓝 (∫ θ in Ioo 0 π, foldedWeight w θ * f θ)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun v θ => foldedWeight w θ * capCharge S r v θ)
    (μ := volume.restrict (Ioo 0 π)) (fun _ => r^2 * (2*c))
  · exact .of_forall fun v => (integrable_charge hb hm r v).aestronglyMeasurable
  · refine .of_forall fun v => .of_forall fun θ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hm.abs_le_one 1 _)).trans
      (capCharge_abs_le hb _ _ _)
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact (ht θ hθ).const_mul _

theorem angleMean_continuousAt (hb : SiteBound S c) (hr : 0 < r)
    (hm : Mask (angleMask w) ε) (hv : 0 ≤ v) :
    ContinuousAt (angleMean S r w) v :=
  angleMean_converges hb hm (f := capCharge S r v) fun _ hθ =>
    capCharge_continuousAt hb hr hv hθ

theorem angleMean_tendsto (h : Submodular S) (hb : SiteBound S c) (hr : 0 < r)
    (hm : Mask (angleMask w) ε) :
    Tendsto (angleMean S r w) atTop (𝓝 (fullMean S r w)) :=
  angleMean_converges hb hm (f := fullCharge S r) fun _ hθ =>
    capCharge_tendsto h hb hr hθ

theorem angleMean_zero (S : Finset Site → ℝ) (hr : 0 < r) (w : ℝ → ℝ) :
    angleMean S r w 0 = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro θ hθ
  rw [capCharge_zero S hr hθ, mul_zero]

end UniqueCFT.Entropy.Sweep.Inner
end
