module

public import StressTensor.IsingIII.Tilt.Boost.Euclidean
public import StressTensor.IsingIII.OPE.Buffered.Observation.Basic
import StressTensor.IsingIII.Tilt.Order.Main

/-! A single spatial direction separates all observation times on a
short positive arc. A common time translation allows arbitrary initial
times and cancels after rotation. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Observation

open Filter QFTInfra.Foundation
open scoped Topology

variable {n : ℕ}

theorem exists_tilt {X : Config 2 n} (hX : Function.Injective X) :
    ∃ v : Circle, ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      Function.Injective (fun i => Tilt.rotate v θ (X i) 0) := by
  obtain ⟨B, hB⟩ := (Set.finite_range (fun i => -(X i 0))).bddAbove
  let a : Point 2 := fun k => if k = 0 then B + 1 else 0
  let Y : Config 2 n := fun i => X i + a
  have hY : Function.Injective Y := fun _ _ he => hX (add_right_cancel he)
  have hp (i : Fin n) : 0 < Y i 0 := by
    change 0 < X i 0 + (B + 1)
    exact neg_lt_iff_pos_add'.mp ((hB (Set.mem_range_self i)).trans_lt (lt_add_one B))
  obtain ⟨v, π, _, ht⟩ := Tilt.ordered_tilt hY hp
  refine ⟨v, ?_⟩
  filter_upwards [ht] with θ hθ
  intro i j he
  obtain ⟨i, rfl⟩ := π.surjective i
  obtain ⟨j, rfl⟩ := π.surjective j
  apply congrArg π
  apply hθ.2.injective
  change Tilt.clock v θ (Y (π i)) = Tilt.clock v θ (Y (π j))
  simp only [← Tilt.rotate_time, Y, Tilt.rotate_add_points, Pi.add_apply, he]

#check @exists_tilt
#print axioms exists_tilt

end StressTensor.IsingIII.OPE.Buffered.Observation
