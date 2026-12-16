module

public import UniqueCFT.Entropy.Partition.Measurement
public import UniqueCFT.Entropy.Curve.Increment
import Mathlib.Tactic.Linarith

/-! Data processing for each elementary change of the comparison
region. Promotion of a classical system back to a quantum one uses
the complementary regions of the finite pure state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Finset Partition

def siteIncrement (S : Finset Site → Finset Site → ℝ) (P B Q C V : Finset Site) : ℝ :=
  (S P (B ∪ V) - S P B) - (S Q (C ∪ V) - S Q C)

variable {S : Finset Site → Finset Site → ℝ} {A P B T V X : Finset Site}

theorem siteIncrement_empty (P B Q C : Finset Site) :
    siteIncrement S P B Q C ∅ = 0 := by simp [siteIncrement]

theorem extend_probe (h : Law A S) (hp : P ⊆ A) (hi : X ⊆ V) (hd : Disjoint T V) :
    siteIncrement S P B P (B ∪ T) X ≤ siteIncrement S P B P (B ∪ T) V := by
  have he (Y : Finset Site) : siteIncrement S P B P (B ∪ T) Y = cmi (S P) T B Y := by
    rw [cmi,siteIncrement,union_comm B T]
    ring
  rw [he,he]
  exact (h.submodular P hp).cmi_mono Subset.rfl hi hd

theorem record_probe (h : Law A S) (hp : P ⊆ A)
    (ht : T ⊆ A \ P) (hb : B ∪ V ⊆ A \ (P ∪ T)) (hi : X ⊆ V) :
    siteIncrement S P B (P ∪ T) B X ≤ siteIncrement S P B (P ∪ T) B V := by
  unfold siteIncrement
  linarith only [h.gain_mono hp ht (union_subset_union Subset.rfl hi) hb]

theorem promote_probe (h : Law A S) (hp : P ⊆ A)
    (ht : T ⊆ A \ P) (hb : B ∪ V ⊆ A \ (P ∪ T)) (hi : X ⊆ V) :
    siteIncrement S (P ∪ T) B P (B ∪ T) X ≤ siteIncrement S (P ∪ T) B P (B ∪ T) V := by
  let W := A \ (P ∪ T)
  have he (Y : Finset Site) (hy : Y ⊆ V) :
      S P (B ∪ T ∪ Y) - S (P ∪ T) (B ∪ Y) =
      S P (W \ (B ∪ Y)) - S (P ∪ T) (W \ (B ∪ Y)) := by
    have hY : B ∪ Y ⊆ W := (union_subset_union Subset.rfl hy).trans hb
    have h₁ := h.pure P hp (B ∪ T ∪ Y) (W \ (B ∪ Y))
      (by unfold W; grind [Finset.disjoint_left]) (by unfold W; ext i; grind)
    have h₂ := h.pure _ (union_subset hp (ht.trans sdiff_subset)) (B ∪ Y) _
      disjoint_sdiff_self_right (union_sdiff_of_subset hY)
    rw [h₁,h₂]
  have hs : W \ (B ∪ V) ⊆ W \ (B ∪ X) := by grind
  unfold siteIncrement
  linarith only [he X hi,he V Subset.rfl,h.gain_mono hp ht hs sdiff_subset]

end UniqueCFT.Entropy.Sweep.Curve
end
