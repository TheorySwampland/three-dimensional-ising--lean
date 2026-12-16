module

public import UniqueCFT.Entropy.TubeCost
public import UniqueCFT.Entropy.TubeRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The excess of the straight arm over its linear growth is the contact
information with a half-infinite arm. Its right derivative controls the
defect uniformly in the longer arm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Filter Set
open scoped Topology

variable {S : Finset Site → ℝ} {r u v c : ℝ}

/-- The long-tube entropy per unit length at radius r. -/
def lineRate (S : Finset Site → ℝ) (r : ℝ) : ℝ := rate (cost S r)

/-- Excess of a finite straight arm over the linear rate. -/
def excess (S : Finset Site → ℝ) (r u : ℝ) : ℝ :=
  cost S r u - diskCost S r - u * lineRate S r

@[simp] theorem excess_zero (S : Finset Site → ℝ) (r : ℝ) : excess S r 0 = 0 := by
  simp [excess]

theorem lineRate_nonneg (hp : ∀ t, 0 ≤ S t) (r : ℝ) : 0 ≤ lineRate S r :=
  rate_nonneg (fun x _ => cost_nonneg hp r x)

theorem tendsto_lineRate (h : Submodular S) (hs : TranslationInvariant S)
    (hp : ∀ t, 0 ≤ S t) (r : ℝ) :
    Tendsto (fun l => cost S r l / l) atTop (𝓝 (lineRate S r)) :=
  tendsto_rate (cost_concave h hs hp r) (fun x _ => cost_nonneg hp r x)

theorem excess_concave (h : Submodular S) (hs : TranslationInvariant S)
    (hp : ∀ t, 0 ≤ S t) (r : ℝ) : ConcaveOn ℝ (Ici 0) (excess S r) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := (cost_concave h hs hp r).2 hx hy ha hb hab
  simp only [smul_eq_mul, excess] at hz ⊢
  linarith [congrArg (fun z => z * diskCost S r) hab]

theorem contact_eq_defect (hs : TranslationInvariant S) (r : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    contact S r u v = excess S r u + excess S r v - excess S r (u + v) := by
  rw [contact_eq_cost hs r hu hv]
  unfold excess
  ring

/-- The outer arm can be sent to infinity with the inner arm fixed. -/
theorem tendsto_contact (h : Submodular S) (hs : TranslationInvariant S)
    (hp : ∀ t, 0 ≤ S t) (r : ℝ) (hu : 0 ≤ u) :
    Tendsto (contact S r u) atTop (𝓝 (excess S r u)) := by
  have ht := tendsto_cost_increment (cost_concave h hs hp r) (tendsto_lineRate h hs hp r) hu
  refine (tendsto_const_nhds (x := cost S r u - diskCost S r) |>.sub ht).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
  rw [contact_eq_cost hs r hu hv, add_comm v u]
  ring

theorem excess_nonneg (h : Submodular S) (hs : TranslationInvariant S)
    (hp : ∀ t, 0 ≤ S t) (r : ℝ) (hu : 0 ≤ u) : 0 ≤ excess S r u := by
  apply ge_of_tendsto (tendsto_contact h hs hp r hu)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
  exact contact_nonneg h hs r hu hv

theorem contact_le_excess (h : Submodular S) (hs : TranslationInvariant S)
    (hp : ∀ t, 0 ≤ S t) (r : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    contact S r u v ≤ excess S r u := by
  rw [contact_eq_cost hs r hu hv, excess]
  rcases hu.eq_or_lt with rfl | hu'
  · simp
  have ht := le_slope_of_tendsto (cost_concave h hs hp r) (tendsto_lineRate h hs hp r)
    hv (show v < v + u by linarith)
  rw [slope_def_field, add_sub_cancel_left, le_div_iff₀ hu', add_comm v u] at ht
  linarith

/-- Passing to a short arm after the long-arm limit gives the initial
slope with the entire strip rate deducted. -/
theorem excess_hasDerivWithinAt (hc : HasDerivWithinAt (cost S r) c (Ici 0) 0) :
    HasDerivWithinAt (excess S r) (c - lineRate S r) (Ici 0) 0 := by
  have hd : HasDerivWithinAt (fun x : ℝ => x * lineRate S r) (lineRate S r) (Ici 0) 0 := by
    simpa using (hasDerivWithinAt_id (s := Ici 0) (x := (0 : ℝ))).mul_const (lineRate S r)
  exact (hc.sub_const _).sub hd

theorem tendsto_excess_div (hc : HasDerivWithinAt (cost S r) c (Ici 0) 0) :
    Tendsto (fun u => excess S r u / u) (𝓝[>] 0) (𝓝 (c - lineRate S r)) := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp (excess_hasDerivWithinAt hc)
  rw [Ici_sdiff_left] at ht
  exact ht.congr (fun u => by rw [slope_def_field, excess_zero, sub_zero, sub_zero])

theorem rate_gap_nonneg (h : Submodular S) (hs : TranslationInvariant S)
    (hp : ∀ t, 0 ≤ S t) (hc : HasDerivWithinAt (cost S r) c (Ici 0) 0) :
    0 ≤ c - lineRate S r := by
  apply ge_of_tendsto (tendsto_excess_div hc)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : 0 ≤ u := le_of_lt hu
  exact div_nonneg (excess_nonneg h hs hp r hu') hu'

theorem excess_le (h : Submodular S) (hs : TranslationInvariant S)
    (hp : ∀ t, 0 ≤ S t) (hc : HasDerivWithinAt (cost S r) c (Ici 0) 0) (hu : 0 ≤ u) :
    excess S r u ≤ u * (c - lineRate S r) := by
  rcases hu.eq_or_lt with rfl | hu'
  · simp
  have ht := (excess_concave h hs hp r).slope_le_of_hasDerivWithinAt le_rfl hu hu'
    (excess_hasDerivWithinAt hc)
  rwa [slope_def_field, excess_zero, sub_zero, sub_zero, div_le_iff₀ hu', mul_comm] at ht

/-- Uniform two-arm estimate, including vanishing arms. -/
theorem contact_le_min (h : Submodular S) (hs : TranslationInvariant S)
    (hp : ∀ t, 0 ≤ S t) (hc : HasDerivWithinAt (cost S r) c (Ici 0) 0)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    contact S r u v ≤ min u v * (c - lineRate S r) := by
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv]
    exact (contact_le_excess h hs hp r hu hv).trans (excess_le h hs hp hc hu)
  · have he : contact S r u v = contact S r v u := by
      rw [contact_eq_cost hs r hu hv, contact_eq_cost hs r hv hu,
        add_comm (cost S r u), add_comm u]
    rw [min_eq_right hvu, he]
    exact (contact_le_excess h hs hp r hv hu).trans (excess_le h hs hp hc hv)

end UniqueCFT.Entropy.Sweep
end
