module

public import UniqueCFT.Entropy.SweepOrder
public import UniqueCFT.Entropy.Contact.Sample

/-! Positive ordered increments of the mutual information of a fixed
probe with a growing region. The entropy increments themselves may
have either sign. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → ℝ} {b : ℝ}
    {A B P Q : Finset ι} {i : ι} {f : ι → ℝ}

/-- Information revealed to the probe when one site is added after B. -/
def siteGain (S : Finset ι → ℝ) (P B : Finset ι) (i : ι) : ℝ :=
  cmi S {i} B P

theorem siteGain_eq (S : Finset ι → ℝ) (P B : Finset ι) (i : ι) :
    siteGain S P B i = increment S i B - increment S i (B ∪ P) :=
  cmi_singleton S i B P

theorem siteGain_nonneg (h : Submodular S) (hi : i ∉ P) :
    0 ≤ siteGain S P B i :=
  h.cmi_nonneg_of_disjoint (Finset.disjoint_singleton_left.mpr hi)

theorem siteGain_le (h : Submodular S) (hp : P ⊆ Q) (hi : i ∉ Q) :
    siteGain S P B i ≤ siteGain S Q B i :=
  h.cmi_mono (Finset.Subset.refl _) hp (Finset.disjoint_singleton_left.mpr hi)

theorem siteGain_abs (hb : SiteBound S b) (P B : Finset ι) (i : ι) :
    |siteGain S P B i| ≤ 2*b := by
  rw [siteGain_eq, two_mul]
  exact (abs_sub _ _).trans (add_le_add (hb _ _) (hb _ _))

/-- Exact chain rule. The probe and the initial region stay fixed
throughout the addition of the new sites. -/
theorem ordered_sum (S : Finset ι → ℝ) (P B : Finset ι) (hf : InjOn f A) :
    (∑ i ∈ A, siteGain S P (B ∪ earlier f A i) i) = cmi S P B A := by
  have he (i : ι) : (B ∪ earlier f A i) ∪ P = (P ∪ B) ∪ earlier f A i := by ac_rfl
  simp only [siteGain_eq, he, Finset.sum_sub_distrib]
  rw [← sweep_eq S B hf, ← sweep_eq S (P ∪ B) hf, cmi]
  ring

/-- The chain rule with a prescribed history at each entry. -/
theorem ordered_history (S : Finset ι → ℝ) (P B : Finset ι) {H : ι → Finset ι}
    (hf : InjOn f A) (he : ∀ i ∈ A, H i = B ∪ earlier f A i) :
    (∑ i ∈ A, siteGain S P (H i) i) = cmi S P B A := by
  rw [← ordered_sum S P B hf]
  exact Finset.sum_congr rfl fun i hi => by rw [he i hi]

/-- The loss for a smaller probe is bounded by the discarded gain
for that same probe when the retained part uses the entire arm. -/
theorem ordered_loss_le (h : Submodular S) (hp : P ⊆ Q) (hd : Disjoint A Q)
    (m : ι → ℝ) (hm : ∀ i ∈ A, 0 ≤ m i) {H : ι → Finset ι}
    (hf : InjOn f A) (he : ∀ i ∈ A, H i = B ∪ earlier f A i) :
    cmi S P B A - (∑ i ∈ A, m i * siteGain S Q (H i) i) ≤
      ∑ i ∈ A, (1-m i) * siteGain S P (H i) i := by
  rw [← ordered_history S P B hf he, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have ht := mul_le_mul_of_nonneg_left
    (siteGain_le (B := H i) h hp (Finset.disjoint_left.mp hd hi)) (hm i hi)
  linarith only [ht]

end UniqueCFT.Entropy.Sweep.Inner
end
