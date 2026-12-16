module

public import UniqueCFT.Lattice.Report.Polymer.Posterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sequential sampling of all active cells in a reading. At the
first site only, we allow a different one-norm bound. This makes the
simultaneous estimate on free sites linear in the current bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

variable {H : Site → Type} [∀ i, Fintype (H i)] {a b : Site → A} {u v : HiddenState H}

namespace Density

variable {w : Density A H} {B : ℝ}

def Control (w : Density A H) (I : Finset Site) (r B : ℝ) : Prop :=
  ∀ i ∈ I, Bound r i ∅ (field w I i) B

structure Regular (w : Density A H) (J : Finset Site) (r B : ℝ) : Prop where
  live : ∀ I, I ⊆ J → Live w I
  fields : ∀ I, I ⊆ J → Control w I r B

theorem Regular.mono (h : Regular w J r B) (hi : I ⊆ J) : Regular w I r B :=
  ⟨fun _ hs => h.live _ (hs.trans hi),fun _ hs => h.fields _ (hs.trans hi)⟩

variable [Fintype Y] {f : Table A (HiddenState H) Y}

theorem Regular.sample (h : Regular w J r B) (hr : 0 ≤ r) (hb : 1 ≤ B)
    (hi : I ⊆ J) (hs : Local S f) (hf : Bound r p S f C)
    (hn : (I ∩ S).card ≤ n) :
    Bound r p S (expect w I f) (B^n*C) := by
  induction n generalizing I with
  | zero =>
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    rw [expect_out w f hs (Finset.disjoint_iff_inter_eq_empty.mpr (by rwa [Finset.inter_comm]))
      (h.live _ hi),pow_zero,one_mul]
    exact hf
  | succ n ih =>
    by_cases hd : Disjoint S I
    · rw [expect_out w f hs hd (h.live _ hi)]
      exact hf.mono (le_mul_of_one_le_left (hf.nonneg hr) (one_le_pow₀ hb))
    obtain ⟨i,hs',hi'⟩ := Finset.not_disjoint_iff.mp hd
    have hh : ((I.erase i) ∩ S).card ≤ n := by
      have he : I.erase i ∩ S = (I ∩ S).erase i := by ext; simp
      rw [he,Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hi',hs'⟩)]
      omega
    have hh' := (Finset.erase_subset i I).trans hi
    rw [tower w f hi' (h.live _ hh'),pow_succ',mul_assoc]
    exact (h.fields _ hi i hi').average (ih hh' hh) hr (Finset.mem_insert_of_mem hs') _

theorem first (hr : 0 ≤ r) (hb : 1 ≤ B)
    (h : Live w I) (he : ∀ i ∈ I, Regular w (I.erase i) r B) (hh : Control w I r D)
    (hd : 1 ≤ D) (hs : Local S f) (hf : Bound r p S f C) :
    Bound r p S (expect w I f) (D * (B^S.card * C)) := by
  by_cases ht : Disjoint S I
  · rw [expect_out w f hs ht h]
    have hp := hf.nonneg hr
    have hp' := one_le_pow₀ (n := S.card) hb
    exact hf.mono ((le_mul_of_one_le_left hp hp').trans
      (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hp') hp) hd))
  obtain ⟨i,hi',hi⟩ := Finset.not_disjoint_iff.mp ht
  have hi'' := he i hi
  rw [tower w f hi (hi''.live _ (Finset.Subset.refl _))]
  exact (hh i hi).average (hi''.sample hr hb (Finset.Subset.refl _) hs hf
    (Finset.card_le_card Finset.inter_subset_right)) hr (Finset.mem_insert_of_mem hi') _

end Density

end UniqueCFT.Report.Polymer
end
