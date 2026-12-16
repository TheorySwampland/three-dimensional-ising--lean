module

public import UniqueCFT.Entropy.Inner.Weight

/-! An actual finite probe can be kept fixed throughout an ordered
sweep. The part not detected by a mask is charged to that same probe
before enlarging it to the entire left arm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Partition

variable {S : Finset Site → ℝ} {b r u v : ℝ} {m : ℂ → ℝ} {P : Set ℂ}

/-- Mutual information with the swept region, for a probe at its
original position on the lattice. -/
def probeInfo (S : Finset Site → ℝ) (P : Set ℂ) (r v : ℝ) :=
  mutualCost S P (tube r 0 v)

theorem probeInfo_zero (S : Finset Site → ℝ) (P : Set ℂ) (r : ℝ) :
    probeInfo S P r 0 = mutualCost S P (ball 0 r) := by
  rw [probeInfo, tube_singleton, Complex.ofReal_zero]

/-- The horizontal first-order formula, summed over all new cap sites. -/
theorem probeInfo_sub (h₀ : S ∅ = 0) (hP : Window P) (hv : 0 ≤ v) (r : ℝ) :
    probeInfo S P r v - probeInfo S P r 0 =
      ∫ ω, capReading S P r v (fun _ => 1) ω ∂law := by
  obtain ⟨hi, he⟩ := sampleInfo_average h₀ hP (window_tube r 0 v)
  obtain ⟨hj, hf⟩ := sampleInfo_average h₀ hP (window_ball 0 r)
  rw [probeInfo_zero, probeInfo, mutualCost, mutualCost, ← he, ← hf, ← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards [ae_arrival_inj r v] with ω hω
  simp only [capReading, one_mul, cap_sum_eq _ _ hω, sampleInfo,
    ← ball_union_wing r hv, sites_union isBounded_ball (window_wing _ _ _).bounded,
    cmi_chain, Finset.empty_union, add_sub_cancel_left]

theorem capReading_mono (h : Submodular S) {Q : Set ℂ} (hQ : Window Q)
    (hpq : P ⊆ Q) (hd : Disjoint (wing r 0 v) Q) (hm : ∀ z, 0 ≤ m z) (ω : Circle × ℂ) :
    capReading S P r v m ω ≤ capReading S Q r v m ω := by
  have ht := sites_disjoint (window_wing _ _ _) hQ hd ω
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (siteGain_le h (sites_mono hQ.bounded hpq ω) (Finset.disjoint_left.mp ht hi)) (hm _)

theorem capReading_split (S : Finset Site → ℝ) (P : Set ℂ) (r v : ℝ)
    (m : ℂ → ℝ) (ω : Circle × ℂ) :
    capReading S P r v (fun _ => 1) ω =
      capReading S P r v m ω + capReading S P r v (fun z => 1 - m z) ω := by
  unfold capReading
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem probeInfo_split (h₀ : S ∅ = 0) (hb : SiteBound S b) (hP : Window P) (hv : 0 ≤ v)
    (hm : Measurable m) (hm₀ : ∀ z, 0 ≤ m z) (hm₁ : ∀ z, m z ≤ 1) (r : ℝ) :
    probeInfo S P r v - probeInfo S P r 0 =
      (∫ ω, capReading S P r v m ω ∂law) +
      (∫ ω, capReading S P r v (fun z => 1-m z) ω ∂law) := by
  have h₁ := integrable_capReading hb hP r v hm (fun z => by
    rw [abs_of_nonneg (hm₀ z)]; exact hm₁ z)
  have h₂ := integrable_capReading hb hP r v (m := fun z => 1 - m z) (measurable_const.sub hm) (fun z => by
    rw [abs_of_nonneg (sub_nonneg.mpr (hm₁ z))]; exact sub_le_self _ (hm₀ z))
  rw [probeInfo_sub h₀ hP hv, ← integral_add h₁ h₂]
  exact integral_congr_ae (.of_forall (capReading_split S P r v m))

theorem weightedContact_le (h : Submodular S) (hb : SiteBound S b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hm : Measurable m) (hm₀ : ∀ z, 0 ≤ m z) (hm₁ : ∀ z, m z ≤ 1) (r : ℝ) :
    weightedContact S r u v m ≤ contact S r u v := by
  rw [← weightedContact_one, weightedContact, weightedContact]
  have hd := wing_disjoint r hu hv
  refine integral_mono
    (integrable_capReading hb (window_wing _ _ _) _ _ hm
      (fun z => by rw [abs_of_nonneg (hm₀ z)]; exact hm₁ z))
    (integrable_capReading hb (window_wing _ _ _) _ _ measurable_const (by simp)) ?_
  intro ω
  rw [capReading_split S _ r v m]
  exact le_add_of_nonneg_right (capReading_nonneg h (window_wing _ _ _) hd.symm
    (fun z => sub_nonneg.mpr (hm₁ z)) ω)

/-- The positive part of the loss is controlled by the discarded
roots of the original fixed probe. This also holds for asymmetric masks. -/
theorem probe_loss_le (h : Submodular S) (h₀ : S ∅ = 0) (hb : SiteBound S b)
    (hP : Window P) (hp : P ⊆ wing r (-u) 0) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hm : Measurable m) (hm₀ : ∀ z, 0 ≤ m z) (hm₁ : ∀ z, m z ≤ 1) :
    max (probeInfo S P r v - probeInfo S P r 0 - weightedContact S r u v m) 0 ≤
      ∫ ω, capReading S P r v (fun z => 1-m z) ω ∂law := by
  have hd := (wing_disjoint r hu hv).symm
  have hm' (z) : |m z| ≤ 1 := by rw [abs_of_nonneg (hm₀ z)]; exact hm₁ z
  have he : (∫ ω, capReading S P r v m ω ∂law) ≤ weightedContact S r u v m :=
    integral_mono (integrable_capReading hb hP _ _ hm hm')
      (integrable_capReading hb (window_wing _ _ _) _ _ hm hm')
      (capReading_mono h (window_wing _ _ _) hp hd hm₀)
  rw [probeInfo_split h₀ hb hP hv hm hm₀ hm₁]
  refine max_le (by linarith only [he]) ?_
  exact integral_nonneg (capReading_nonneg h hP (hd.mono_right hp)
    (fun z => sub_nonneg.mpr (hm₁ z)))

end UniqueCFT.Entropy.Sweep.Inner
end
