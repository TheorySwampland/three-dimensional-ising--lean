module

public import UniqueCFT.Entropy.Half.Bridge
public import UniqueCFT.Entropy.SweepOrder
public import UniqueCFT.Entropy.Loop.ForceFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Summing a sweep in opposite orders. Positivity allows us to
retain only the sites in a probe. The comparison uses an arbitrary
ordering of tied arrivals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Half

open Finset Sweep Sweep.TwoSided

variable {ι : Type*} [DecidableEq ι]

def Weak (S : Finset ι → ℝ) : Prop :=
  ∀ (i : ι) (A B : Finset ι), i ∉ A → i ∉ B → Disjoint A B →
    0 ≤ increment S i A + increment S i B

section
variable {S : Finset Site → ℝ} {M : ℝ} {A B : Finset Site}

theorem weak_zero (hs : Submodular S) (hb : SiteBound S M) (he : ExteriorDecay S)
    (ha : 0 ∉ A) (hb' : 0 ∉ B) (hd : Disjoint A B) :
    0 ≤ increment S 0 A + increment S 0 B := by
  have h₁ : Represents (A : Set Site) A := fun i =>
    ⟨fun hi => ⟨fun hz => ha (hz ▸ hi), hi⟩, fun hi => hi.2⟩
  have h₂ : Represents (B : Set Site) B := fun i =>
    ⟨fun hi => ⟨fun hz => hb' (hz ▸ hi), hi⟩, fun hi => hi.2⟩
  have hc : (A : Set Site) ⊆ (B : Set Site)ᶜ := fun _ hi => Finset.disjoint_left.mp hd hi
  have ht := score_antitone hs hb hc
  rw [score_compl, h₂.score_eq hs hb he, h₁.score_eq hs hb he] at ht
  linarith only [ht]

theorem weak (hs : Submodular S) (ht : TranslationInvariant S) (hb : SiteBound S M)
    (he : ExteriorDecay S) : Weak S := by
  intro i A B ha hb' hd
  let f := fun j => j + -i
  have hn (X : Finset Site) (hx : i ∉ X) : 0 ∉ X.image f := by
    intro h
    obtain ⟨j,hj,hz⟩ := Finset.mem_image.mp h
    have he : j = i := sub_eq_zero.mp hz
    exact hx (he ▸ hj)
  have hh : Disjoint (A.image f) (B.image f) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k,hk,hkj⟩ := Finset.mem_image.mp hy
    exact Finset.disjoint_left.mp hd hj ((add_right_cancel hkj) ▸ hk)
  have h := weak_zero hs hb he (hn A ha) (hn B hb') hh
  have h₁ := ht.increment_add (-i) i A
  have h₂ := ht.increment_add (-i) i B
  rw [add_neg_cancel] at h₁ h₂
  rw [← h₁, ← h₂]
  exact h

end

def paired (S : Finset ι → ℝ) (E : Finset ι) (i : ι) (T : Finset ι) :=
  increment S i T + increment S i (E \ insert i T)

variable {S : Finset ι → ℝ} {J A V E : Finset ι}

theorem paired_nonneg (h : Weak S) (i : ι) (T E : Finset ι) (hi : i ∉ T) :
    0 ≤ paired S E i T :=
  h i _ _ hi (by simp) (disjoint_sdiff_self_right.mono_left (subset_insert _ _))

theorem paired_increment (S : Finset ι → ℝ) (T : Finset ι) {i : ι} (hi : i ∉ T) (he : i ∈ E) :
    increment (fun Z => S Z - S (E \ Z)) i T = paired S E i T := by
  have hu : insert i (E \ insert i T) = E \ T := by ext; grind
  unfold paired increment
  rw [hu]
  ring

theorem sweep_lower (h : Weak S) (hj : J ⊆ A) (ha : A ⊆ V) (hv : V ⊆ E)
    (clock : ι → ℝ) (g : ι → ℝ)
    (ht : ∀ i ∈ J, ∀ T, earlier clock A i ⊆ T → T ⊆ earlierOrTied clock A i →
      g i ≤ paired S E i ((V \ A) ∪ T)) :
    ∑ i ∈ J, g i ≤ gain S A V E := by
  obtain ⟨H,hH,hF⟩ := exists_sweep_order clock A
  let F := fun Z => S Z - S (E \ Z)
  let T := fun i => V \ A ∪ H i
  have he := hF F (V \ A)
  rw [sdiff_union_of_subset ha] at he
  have hn (i) (hi : i ∈ A) : i ∉ T i := by
    intro hh
    have hm := (mem_union.mp hh).resolve_left (fun h' => (mem_sdiff.mp h').2 hi)
    exact (mem_erase.mp (mem_filter.mp ((hH i hi).2 hm)).1).1 rfl
  calc
    ∑ i ∈ J, g i ≤ ∑ i ∈ J, paired S E i (T i) :=
      sum_le_sum fun i hi => ht i hi _ (hH i (hj hi)).1 (hH i (hj hi)).2
    _ ≤ ∑ i ∈ A, paired S E i (T i) :=
      sum_le_sum_of_subset_of_nonneg hj (fun i hi _ => paired_nonneg h _ _ _ (hn i hi))
    _ = ∑ i ∈ A, increment F i (T i) :=
      sum_congr rfl fun i hi => (paired_increment S _ (hn i hi) (hv (ha hi))).symm
    _ = F V - F (V \ A) := he.symm
    _ = gain S A V E := by unfold F gain; ring

end UniqueCFT.Entropy.Half
end
