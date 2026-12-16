module

public import UniqueCFT.Entropy.Isolated.LatticeDelete
public import UniqueCFT.Entropy.Isolated.Window
public import UniqueCFT.Entropy.SweepMean

/-! Horizontal translates of a marked window and its averaged deletion
cost. No periodicity of the lattice sampling phase is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Sweep Set

variable {S : Finset Site → ℝ} {A B X : Set ℂ}

theorem window_atX (x : ℝ) (ha : Window A) : Window (atX x A) := by
  refine ⟨ha.measurable.preimage (measurable_id.sub measurable_const), ?_⟩
  obtain ⟨R,hR⟩ := ha.bounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖(x:ℂ)‖,?_⟩
  intro z hz
  simpa only [sub_add_cancel] using
    (norm_add_le (z - (x:ℂ)) (x:ℂ)).trans (add_le_add_left (hR _ hz) ‖(x:ℂ)‖)

theorem average_atX (hs : TranslationInvariant S) (x : ℝ) (ha : Window A) :
    average S (atX x A) = average S A := by
  apply average_translate hs ha (window_atX x ha) (-(x:ℂ))
  intro z
  simp only [atX,mem_ofPred_eq,sub_eq_neg_add]

theorem eraseCost_atX (hs : TranslationInvariant S) (x : ℝ) (ha : Window A) (hx : Window X) :
    eraseCost S (atX x A) (atX x X) = eraseCost S A X := by
  change average S _ - average S (atX x (A \ X)) = _
  rw [average_atX hs _ ha,average_atX hs _ (ha.sdiff hx)]
  rfl

theorem disjoint_translate {x y : ℝ} (hq : ∀ z ∈ X, z - ((y-x:ℝ) : ℂ) ∉ B) :
    Disjoint (atX x X) (atX y B) := by
  rw [disjoint_left]
  intro z hz hw
  apply hq (z-x) hz
  rw [Complex.ofReal_sub,sub_sub_sub_cancel_right]
  exact hw

end UniqueCFT.Entropy.Isolated
end
