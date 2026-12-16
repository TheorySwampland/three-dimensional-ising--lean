module

public import UniqueCFT.Entropy.TubeRegion
public import UniqueCFT.Entropy.TubeConcavity
public import UniqueCFT.Entropy.SubmodularInfo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The straight tube cost is concave, and its defect is precisely the
mean conditional information of the two arms given the entire middle disk.
The conditioning and the two arms use the same sampled lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set
variable {S : Finset Site → ℝ} {r x u v : ℝ}

/-- Average entropy along a straight disk sweep. -/
def cost (S : Finset Site → ℝ) (r l : ℝ) : ℝ := average S (tube r 0 l)

/-- Average entropy of the centered open disk. -/
def diskCost (S : Finset Site → ℝ) (r : ℝ) : ℝ := average S (Metric.ball 0 r)

/-- Mean conditional information of the added left and right arms, given
the middle disk, with no buffer between the three regions. -/
def contact (S : Finset Site → ℝ) (r u v : ℝ) : ℝ :=
  ∫ ω, cmi S (sites ω (tube r (-u) 0 \ tube r 0 0)) (sites ω (tube r 0 0))
    (sites ω (tube r 0 v \ tube r 0 0)) ∂law

@[simp] theorem cost_zero (S : Finset Site → ℝ) (r : ℝ) :
    cost S r 0 = diskCost S r := by simp [cost, diskCost, tube_singleton]

theorem cost_nonneg (hp : ∀ t, 0 ≤ S t) (r l : ℝ) : 0 ≤ cost S r l :=
  average_nonneg hp _

theorem average_tube_eq_cost (hs : TranslationInvariant S) (r a b : ℝ) :
    average S (tube r a b) = cost S r (b - a) := average_tube_shift hs _ _ _

theorem cost_decreasing_increment (h : Submodular S) (hs : TranslationInvariant S)
    (r : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    cost S r x + cost S r (x + u + v) ≤ cost S r (x + u) + cost S r (x + v) := by
  have hz := average_submodular h (window_tube r (-u) x) (window_tube r 0 (x + v))
  rw [tube_inter (neg_nonpos.mpr hu) (le_add_of_nonneg_right hv),
    tube_union (neg_nonpos.mpr hu) hx (le_add_of_nonneg_right hv),
    average_tube_eq_cost hs r (-u) (x + v), average_tube_eq_cost hs r (-u) x,
    sub_neg_eq_add, sub_neg_eq_add, add_right_comm x v u] at hz
  exact hz

/-- Strong subadditivity, stationarity and positivity suffice for concavity
on the closed half-line, including the stationary disk. -/
theorem cost_concave (h : Submodular S) (hs : TranslationInvariant S)
    (hp : ∀ t, 0 ≤ S t) (r : ℝ) : ConcaveOn ℝ (Ici 0) (cost S r) :=
  concaveOn_of_decreasing_increment (fun l _ => cost_nonneg hp r l)
    (fun _ _ _ => cost_decreasing_increment h hs r)

/-- If two enlarged regions both contain the conditioning region, their
mean conditional information has an exact four-entropy expression. -/
theorem integral_cmi_sdiff (S : Finset Site → ℝ) {A B C : Set ℂ}
    (ha : Window A) (hb : Window B) (hc : Window C) (hba : B ⊆ A) (hbc : B ⊆ C) :
    (∫ ω, cmi S (sites ω (A \ B)) (sites ω B) (sites ω (C \ B)) ∂law) =
    average S A + average S C - average S B - average S (A ∪ C) := by
  have h1 := integrable_sites S ha
  have h2 := integrable_sites S hc
  have h3 := integrable_sites S hb
  have h4 := integrable_sites S (ha.union hc)
  have h12 : Integrable (fun ω => S (sites ω A) + S (sites ω C)) law := h1.add h2
  have h123 : Integrable (fun ω => S (sites ω A) + S (sites ω C) - S (sites ω B)) law :=
    h12.sub h3
  unfold average
  rw [← integral_add h1 h2, ← integral_sub h12 h3, ← integral_sub h123 h4]
  apply integral_congr_ae
  filter_upwards with ω
  have hl := sites_mono ha.bounded hba ω
  have hr := sites_mono hc.bounded hbc ω
  rw [sites_sdiff ha.bounded hb.bounded, sites_sdiff hc.bounded hb.bounded,
    sites_union ha.bounded hc.bounded, cmi,
    Finset.sdiff_union_of_subset hl, Finset.union_sdiff_of_subset hr,
    show sites ω A ∪ (sites ω C \ sites ω B) = sites ω A ∪ sites ω C from by
      calc
        _ = (sites ω A ∪ sites ω B) ∪ (sites ω C \ sites ω B) := by
          rw [Finset.union_eq_left.mpr hl]
        _ = _ := by rw [Finset.union_assoc, Finset.union_sdiff_of_subset hr]]

/-- The contact cost is exactly the two-arm subadditivity defect. -/
theorem contact_eq_cost (hs : TranslationInvariant S) (r : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    contact S r u v = cost S r u + cost S r v - diskCost S r - cost S r (u + v) := by
  rw [contact, integral_cmi_sdiff S (window_tube _ _ _) (window_tube _ _ _) (window_tube _ _ _)
    (tube_mono (neg_nonpos.mpr hu) le_rfl _) (tube_mono le_rfl hv _),
    tube_union (neg_nonpos.mpr hu) le_rfl hv, average_tube_eq_cost hs r (-u) 0,
    average_tube_eq_cost hs r (-u) v, sub_neg_eq_add, sub_neg_eq_add, zero_add, add_comm v u,
    ← cost_zero]
  rfl

theorem contact_nonneg (h : Submodular S) (hs : TranslationInvariant S) (r : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ contact S r u v := by
  have hz := cost_decreasing_increment h hs r le_rfl hu hv
  rw [cost_zero, zero_add, zero_add] at hz
  rw [contact_eq_cost hs r hu hv]
  linarith

end UniqueCFT.Entropy.Sweep
end
