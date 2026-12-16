module

public import UniqueCFT.Entropy.Inner.Radial.Symmetry
public import UniqueCFT.Entropy.Inner.Polygon.Arc
public import UniqueCFT.Geometry.Polygon.RadialTurn

/-! Recenter the lattice window and its moving root. The original
orientation average is invariant under the cyclic action. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open Set Geometry.Polygon

theorem window_centered (n : ℕ) (q r : ℝ) : Window (centered n q r) := by
  have hw := window_rounded n (side n q r) r
  refine ⟨hw.measurable.preimage (measurable_id.sub measurable_const), ?_⟩
  obtain ⟨R,hR⟩ := hw.bounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖radialVertex n q r‖, ?_⟩
  intro z hz
  have ht := norm_add_le (z - radialVertex n q r) (radialVertex n q r)
  rw [sub_add_cancel] at ht
  exact ht.trans (add_le_add_left (hR _ hz) _)

theorem average_centered {S : Finset Site → ℝ} (hs : TranslationInvariant S)
    (n : ℕ) (q r : ℝ) : average S (centered n q r) = average S (rounded n (side n q r) r) := by
  apply average_translate hs (window_rounded _ _ _) (window_centered _ _ _) (-radialVertex n q r)
  intro z
  rw [add_comm, ← sub_eq_add_neg]
  rfl

theorem rootCost_centered (S : Finset Site → ℝ) (n : ℕ) (q r : ℝ) (z : ℂ) :
    rootCost S (centered n q r) z =
      rootCost S (rounded n (side n q r) r) (z - radialVertex n q r) := by
  have he (w : ℂ) : rotation 1 w + radialVertex n q r ∈ centered n q r ↔
      w ∈ rounded n (side n q r) r := by
    simp [centered]
  simpa only [rotation_apply, Circle.coe_one, one_mul, sub_add_cancel] using
    rootCost_motion S 1 (radialVertex n q r) he (z - radialVertex n q r)

theorem rootCost_centered_turn {n : ℕ} (hn : 2 ≤ n) (S : Finset Site → ℝ)
    (q r : ℝ) (k : ℕ) (z : ℂ) :
    rootCost S (centered n q r) (rotation (cycle n ^ k) z) = rootCost S (centered n q r) z := by
  have he (w : ℂ) : rotation (cycle n ^ k) w + 0 ∈ centered n q r ↔ w ∈ centered n q r := by
    rw [add_zero, rotation_apply, mem_centered_turn hn]
  simpa only [add_zero] using rootCost_motion S (cycle n ^ k) 0 he z

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
