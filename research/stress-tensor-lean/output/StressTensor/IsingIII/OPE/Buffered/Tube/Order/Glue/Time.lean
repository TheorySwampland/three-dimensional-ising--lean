module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Basic
import UniqueCFT.Conformal.WardTime
import Mathlib.Data.Fin.Tuple.Sort

/-! Configurations with distinct time coordinates are dense and admit
a strict time order, including for the empty list of labels. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open QFTInfra.Foundation

theorem dense_time (n : ℕ) :
    Dense {X : Config 2 n | Function.Injective fun i => X i 0} := by
  intro X
  obtain ⟨Y, hY, ht⟩ := UniqueCFT.exists_time_separating_curve X
  exact mem_closure_of_tendsto hY ht

theorem sort_time {n : ℕ} (X : Config 2 n) (h : Function.Injective fun i => X i 0) :
    ∃ π : Equiv.Perm (Fin n), StrictMono (fun i => X (π i) 0) := by
  let t : Fin n → ℝ := fun i => X i 0
  exact ⟨Tuple.sort t, (Tuple.monotone_sort t).strictMono_of_injective
    (h.comp (Tuple.sort t).injective)⟩

#check @dense_time
#print axioms dense_time
#check @sort_time
#print axioms sort_time

end StressTensor.IsingIII.OPE.Buffered.Tube
