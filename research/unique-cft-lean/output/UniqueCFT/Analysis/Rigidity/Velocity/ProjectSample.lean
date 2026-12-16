module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectGroup
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectTube
import Mathlib.Tactic.Linarith

/-! For the tubes of an affine fit the witness for every projection
is explicit. In particular the cost of changing the order is controlled
by the initial error, without a factor for the number of samples. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u v x y z : E} {L k m δ r s C η : ℝ} {F : E → ℝ} {S : Set E}

def sample (h : (shared F C k η S z).Nonempty) (w : S) : Pass E where
  ball := tubeBody (tube_exists h w.property)
  center := w.val
  slope := k
  weight := fun _ => 1
  bounds := fun _ => ⟨zero_le_one,le_rfl⟩

def samples (h : (shared F C k η S z).Nonempty) (p : List S) := p.map (sample h)

variable (h : (shared F C k η S z).Nonempty) {b : E} {p q : List S}

theorem samples_hold (hb : b ∈ shared F C k η S z) (p : List S) (y : E) :
    holds (samples h p) y (k • y+b) := by
  intro a ha
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
  exact tube_shared hb w.property y

theorem samples_ordered (hl : L ≤ k) (p : List S) : ordered L k (samples h p) := by
  induction p generalizing L with
  | nil => exact hl
  | cons w p ih => exact ⟨hl,ih le_rfl⟩

theorem samples_same (p : List S) (x y : E) :
    ∀ a ∈ samples h p, a.weight x = a.weight y := by
  intro a ha
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
  rfl

theorem samples_change (hb : b ∈ shared F C k η S z)
    (hl : L ≤ k) (hi : Increment L m x y u v) (e : p.Perm q)
    (hr : r ∈ Icc (0:ℝ) 1)
    (hd : |s-r| * (2*‖v-(k • y+b)‖) ≤ δ*‖y-x‖) :
    Increment k (m-δ) x y
      (interpolate r (run (samples h p) x u) (run (samples h q) x u))
      (interpolate s (run (samples h p) y v) (run (samples h q) y v)) :=
  change_order (samples_ordered h hl p) (samples_ordered h hl q) hi
    (samples_same h p _ _) (e.map _) (samples_hold h hb p y) hr hd

theorem samples_last (p : List S) (w : S) (y u : E) :
    run (samples h (p ++ [w])) y u - k • (y-w.val) ∈ tube F C η w.val := by
  unfold samples
  rw [List.map_append,run_append]
  exact (sample h w).step_on (x := y) rfl _

theorem samples_center (p : List S) (w : S) (u : E) :
    run (samples h (p ++ [w])) w.val u ∈ tube F C η w.val := by
  simpa only [sub_self,smul_zero,sub_zero] using samples_last h p w w.val u

end UniqueCFT.Rigidity.Velocity.Pass
end
