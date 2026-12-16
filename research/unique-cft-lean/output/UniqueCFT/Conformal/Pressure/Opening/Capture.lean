module

public import UniqueCFT.Conformal.Pressure.Budget.Capture
public import UniqueCFT.Conformal.Pressure.Local
public import UniqueCFT.Geometry.Pulse.Short.Rest
public import UniqueCFT.Entropy.Pulse.Hull

/-! Quadratically weighted convergence captures each sufficiently
small open neighborhood on the desired side of the cut. This works
both before reflection and after a fixed exterior restriction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra Filter Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : Net H) {g : Profile} {k : ℕ → Profile}

theorem capture_positive
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |k n x-g x| ≤ ε*(1+x^2)) :
    Pressure.oppositeCut N g ≤ limitHull (fun n => Pressure.oppositeCut N (k n)) := by
  have hn : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ x, |(-k n) x - (-g) x| ≤ ε*(1+x^2) := by
    intro ε hε
    filter_upwards [he ε hε] with n h
    intro x
    rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
    exact h x
  apply N.generate _ _ (isOpen_opposite _)
  intro p hp
  obtain ⟨T,ho,ht,hu⟩ := Pressure.Budget.local_capture hn
    (show reflect p ∈ region (-g) from hp)
  exact ⟨_,ho.preimage continuous_reflect,ht,limitHull.eventual
    (hu.mono fun _ h => N.mono (preimage_mono h))⟩

theorem capture_negative (w : ℝ)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |k n x-g x| ≤ ε*(1+x^2)) :
    N.alg (leftover w g) ≤ limitHull (fun n => N.alg (leftover w (k n))) := by
  apply N.generate _ _ (leftover_open _ _)
  intro p hp
  obtain ⟨T,ho,ht,hu⟩ := Pressure.Budget.local_capture he hp.1
  exact ⟨_,ho.inter (outside_open w),⟨ht,hp.2⟩,limitHull.eventual
    (hu.mono fun _ h => N.mono (inter_subset_inter h Subset.rfl))⟩

end UniqueCFT.Entropy.Pulse
end
