module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith

/-! At each point of the first region the distance to the other
region dominates both a prescribed cutoff and the distance to one
of a finite family of tips. The second region need not be bounded. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Column

def Proximity (P Q : Set ℂ) (T : Finset ℂ) (R δ K : ℝ) : Prop :=
  ∀ z ∈ P, ∃ t ∈ T, ‖z-t‖ ≤ R ∧ ∀ w ∈ Q, max δ ‖z-t‖ ≤ K * dist z w

namespace Proximity

variable {P Q P' Q' : Set ℂ} {T T' : Finset ℂ} {R δ K R' δ' K' : ℝ}

theorem disjoint (h : Proximity P Q T R δ K) (hd : 0 < δ) : Disjoint P Q := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  obtain ⟨t,_,_,ht⟩ := h z hz
  have he := (le_max_left δ _).trans (ht z hw)
  rw [dist_self,mul_zero] at he
  exact hd.not_ge he

theorem mono (h : Proximity P Q T R δ K) (hp : P' ⊆ P) (hq : Q' ⊆ Q) :
    Proximity P' Q' T R δ K := by
  intro z hz
  obtain ⟨t,ht,hu,hg⟩ := h z (hp hz)
  exact ⟨t,ht,hu,fun w hw => hg w (hq hw)⟩

theorem relax (h : Proximity P Q T R δ K) (ht : T ⊆ T') (hr : R ≤ R')
    (hd : δ' ≤ δ) (hk : K ≤ K') : Proximity P Q T' R' δ' K' := by
  intro z hz
  obtain ⟨t,hm,hu,hg⟩ := h z hz
  exact ⟨t,ht hm,hu.trans hr,fun w hw => (max_le_max hd le_rfl).trans
    ((hg w hw).trans (mul_le_mul_of_nonneg_right hk dist_nonneg))⟩

theorem union_left (h : Proximity P Q T R δ K) (h' : Proximity P' Q T R δ K) :
    Proximity (P ∪ P') Q T R δ K :=
  fun z hz => hz.elim (h z) (h' z)

end Proximity
end UniqueCFT.Entropy.Sweep.Column
