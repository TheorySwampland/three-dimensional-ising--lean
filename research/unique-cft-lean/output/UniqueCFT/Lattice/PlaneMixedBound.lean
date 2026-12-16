module

public import UniqueCFT.Lattice.PlanePinProduct
public import UniqueCFT.Lattice.Record.Separated
public import UniqueCFT.Lattice.Narrow.Separation
public import UniqueCFT.Entropy.PlaneMixed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Uniform bounds for separated mixed measurements on the critical plane

The comparison only requires a diameter bound on the first region.
All records may vary with the mesh, and the second region may grow
without a diameter bound.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Mutual Filter Narrow
open QFTModel.Ising3D (CriticalState Site)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

/-- Geometry of two finite records in physical coordinates. -/
structure PlaneSeparated (L D a : ℝ) (ω : Circle × ℂ) (P Q : Finset PlaneSite) : Prop where
  diameter : ∀ i ∈ P, ∀ j ∈ P, dist (a • Sweep.position ω i) (a • Sweep.position ω j) ≤ L
  gap : ∀ i ∈ P, ∀ j ∈ Q, D ≤ dist (a • Sweep.position ω j) (a • Sweep.position ω i)

variable {L D a η C : ℝ} {ω : Circle × ℂ}
    {A B P Q Z S T : Finset PlaneSite} {ν : CriticalState}

theorem PlaneSeparated.mono (h : PlaneSeparated L D a ω P Q) (ha : A ⊆ P) (hb : B ⊆ Q) :
    PlaneSeparated L D a ω A B :=
  ⟨fun i hi j hj => h.diameter i (ha hi) j (ha hj), fun i hi j hj => h.gap i (ha hi) j (hb hj)⟩

theorem PlaneSeparated.disjoint (h : PlaneSeparated L D a ω P Q) (hD : 0 < D) : Disjoint P Q := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  exact hD.not_ge (by simpa using h.gap i hi i hj)

/-- Product domination at all prescribed branches of the infinite
volume Ising plane. -/
def PlaneSeparatedBound (ν : CriticalState) (L D η C : ℝ) : Prop :=
  ∀ {a : ℝ} {ω : Circle × ℂ} {P Q Z : Finset PlaneSite}, 0 < a → a ≤ η →
    PlaneSeparated L D a ω P Q → Disjoint Z (P ∪ Q) → ∀ (p : Pattern Z) (hd : Disjoint P Q),
      ProductBound (localJoint (PinnedLaw (planeLaw ν) p) hd) C

theorem exists_planeSeparatedBound (ν : CriticalState) (L : ℝ) (hD : 0 < D) :
    ∃ η C : ℝ, 0 < η ∧ 1 ≤ C ∧ PlaneSeparatedBound ν L D η C := by
  have hstep : 0 < D / 64 := by positivity
  obtain ⟨d, hd⟩ := exists_nat_ge (L / (D / 64))
  obtain ⟨b, C, hb, hC, hbound⟩ := Record.exists_separated_productBound ν d
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b from hb)
  refine ⟨min (D / 64) (D / 64 / b), C, by positivity, hC, ?_⟩
  intro a ω P Q Z ha hη hsep hz p hpq
  obtain ⟨ha₁, ha₂⟩ := le_min_iff.mp hη
  let R := ⌈(D / 64) / a⌉₊
  have hbR : b ≤ R := Nat.cast_le.mp (((le_div_iff₀ ha).mpr
    ((le_div_iff₀' hb').mp ha₂)).trans (Nat.le_ceil _))
  have hR : D / 64 ≤ a * R := (div_le_iff₀' ha).mp (Nat.le_ceil _)
  have hR' : a * R < D / 64 + a := by
    have h := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (div_nonneg hstep.le ha.le)) ha
    rwa [mul_add, mul_div_cancel₀ _ ha.ne', mul_one] at h
  have hcenter : ∃ o : Site, ∀ i ∈ P, latticeRadius (planeEmbed i - o) ≤ d * R := by
    rcases P.eq_empty_or_nonempty with hp | ⟨j, hj⟩
    · exact ⟨0, by simp [hp]⟩
    refine ⟨planeEmbed j, fun i hi => ?_⟩
    have hx := (radius_le_distance ha ω i j).trans (hsep.diameter i hi j hj)
    have hy := (div_le_iff₀ hstep).mp hd
    have hh := hx.trans (hy.trans (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg d)))
    rw [mul_left_comm] at hh
    exact_mod_cast (le_of_mul_le_mul_left hh ha)
  obtain ⟨o, ho⟩ := hcenter
  have hgap (i : PlaneSite) (hi : i ∈ P) (j : PlaneSite) (hj : j ∈ Q) :
      7 * R ≤ latticeRadius (planeEmbed j - planeEmbed i) := by
    have hdist := (hsep.gap i hi j hj).trans (distance_le_radius ha ω j i)
    have h : (7 : ℝ) * R ≤ (latticeRadius (planeEmbed j - planeEmbed i) : ℝ) := by
      apply le_of_mul_le_mul_left _ ha
      linarith only [hdist, hR', ha₁, hD]
    exact_mod_cast h
  apply planePinnedJoint_productBound ν p hz hpq
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop (P ∪ Q))] with n hn
  intro hk
  have hs := Finset.subset_sdiff.mpr ⟨hn, hz.symm⟩
  exact hbound n Z hk p o R hbR P Q (Finset.subset_union_left.trans hs)
    (Finset.subset_union_right.trans hs) ho hgap hpq

namespace PlaneSeparatedBound

variable (h : PlaneSeparatedBound ν L D η C)
include h

theorem joint (ha : 0 < a) (ha' : a ≤ η) (hs : PlaneSeparated L D a ω P Q)
    (hd : Disjoint P Q) : ProductBound (localJoint (planeLaw ν) hd) C := by
  have ht := h ha ha' hs (Finset.disjoint_empty_left _) (fun _ => false) hd
  rwa [pinned_empty] at ht

theorem mixed (ha : 0 < a) (ha' : a ≤ η) (hs : PlaneSeparated L D a ω (A ∪ S) (B ∪ T))
    (h₁ : Disjoint A S) (h₂ : Disjoint B T) (hd : Disjoint (A ∪ S) (B ∪ T)) :
    ProductBound (mixedJoint (planeLaw ν) h₁ h₂ hd) C :=
  (h.joint ha ha' hs hd).readPair _ _

theorem mixedInfo_le (ha : 0 < a) (ha' : a ≤ η) (hs : PlaneSeparated L D a ω (A ∪ S) (B ∪ T))
    (h₁ : Disjoint A S) (h₂ : Disjoint B T) (hd : Disjoint (A ∪ S) (B ∪ T)) :
    mixedInfo (planeLaw ν) A S B T ≤ Real.log C :=
  mixedInfo_le_log _ h₁ h₂ hd (h.joint ha ha' hs hd)

theorem info_le (ha : 0 < a) (ha' : a ≤ η) (hs : PlaneSeparated L D a ω P Q)
    (hz : Disjoint Z (P ∪ Q)) (hd : Disjoint P Q) :
    Partition.info (Pinned.regionProfile (planeLaw ν)) Z P Q ≤ Real.log C := by
  rw [Pinned.regionProfile_info_eq_average _ (hz.mono_right Finset.subset_union_left)
    (hz.mono_right Finset.subset_union_right)]
  calc
    _ ≤ ∑ p : Pattern Z, weight (planeLaw ν) p * Real.log C :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
        (cmi_regionEntropy_le_log _ hd (h ha ha' hs hz p hd)) (weight_nonneg _ _)
    _ = _ := by rw [← Finset.sum_mul, sum_weight, one_mul]

end PlaneSeparatedBound
end UniqueCFT
end
