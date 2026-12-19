module

public import StressTensor.IsingIII.DoubleCone.Euclidean.Domain
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Ordered Euclidean words which remain ordered after moving between
charts. The witnesses lie on the time axis inside the unit ball. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open QFTInfra.Foundation
open StressTensor.IsingIII.OPE.Buffered.Magnetic (Ordered)

/-- Positive-time words ordered both before and after the forward chart. -/
def patch (n : ℕ) : Set (Config 2 n) := {X | Ordered X ∧ Ordered (h ∘ X)}

/-- The corresponding words in the image chart. -/
def inversePatch (n : ℕ) : Set (Config 2 n) := {X | Ordered X ∧ Ordered (hInv ∘ X)}

variable {n : ℕ} {X : Config 2 n}

theorem hInv_comp_h_ordered (hX : Ordered X) : hInv ∘ (h ∘ X) = X :=
  funext fun i => hInv_h (time_ne_ex (hX.1 i))

theorem h_comp_hInv_ordered (hX : Ordered X) : h ∘ (hInv ∘ X) = X :=
  funext fun i => h_hInv (time_ne_neg_ex (hX.1 i))

theorem patch_bijOn (n : ℕ) :
    Set.BijOn (fun X => h ∘ X) (patch n) (inversePatch n) := by
  have hi : Set.LeftInvOn (fun Y => hInv ∘ Y) (fun X => h ∘ X) (patch n) :=
    fun _ hX => hInv_comp_h_ordered hX.1
  refine ⟨?_, hi.injOn, ?_⟩
  · intro X hX
    exact ⟨hX.2, by rw [hInv_comp_h_ordered hX.1]; exact hX.1⟩
  · intro Y hY
    have he := h_comp_hInv_ordered hY.1
    exact ⟨hInv ∘ Y, ⟨hY.2, by rw [he]; exact hY.1⟩, he⟩

private theorem axis_time (t : ℝ) :
    h ![t, 0, 0] 0 = 2 * t / (1 + t ^ 2) := by
  simp [h, euclideanDenom, euclidean_square]

private theorem axis_lt {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    h ![s, 0, 0] 0 < h ![t, 0, 0] 0 := by
  rw [axis_time, axis_time, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hp : s * t < 1 := by
    linarith only [mul_lt_mul_of_pos_left ht hs, hst, ht]
  nlinarith only [mul_pos (sub_pos.mpr hst) (sub_pos.mpr hp)]

/-- Use n evenly spaced times in (0,1). For n = 0 the same
construction gives the empty word. -/
theorem patch_nonempty (n : ℕ) : (patch n).Nonempty := by
  let t (i : Fin n) := ((i.val : ℝ) + 1) / ((n : ℝ) + 1)
  have hd : 0 < (n : ℝ) + 1 := by positivity
  have hp (i : Fin n) : 0 < t i := by unfold t; positivity
  have hb (i : Fin n) : t i < 1 :=
    (div_lt_one hd).mpr (add_lt_add_left (Nat.cast_lt.mpr i.isLt) _)
  have hm : StrictMono t := by
    intro i j hij
    exact div_lt_div_of_pos_right (add_lt_add_left (Nat.cast_lt.mpr (Fin.lt_def.mp hij)) _) hd
  let X : Config 2 n := fun i => ![t i, 0, 0]
  have hX : Ordered X := ⟨hp, hm⟩
  exact ⟨X, hX, fun i => h_time (hX.1 i), fun i j hij => axis_lt (hp i) (hm hij) (hb j)⟩

theorem inversePatch_nonempty (n : ℕ) : (inversePatch n).Nonempty := by
  obtain ⟨X, hX⟩ := patch_nonempty n
  exact ⟨h ∘ X, (patch_bijOn n).mapsTo hX⟩

#check @patch
#print axioms patch
#check @inversePatch
#print axioms inversePatch
#check @hInv_comp_h_ordered
#print axioms hInv_comp_h_ordered
#check @h_comp_hInv_ordered
#print axioms h_comp_hInv_ordered
#check @patch_bijOn
#print axioms patch_bijOn
#check @axis_time
#print axioms axis_time
#check @axis_lt
#print axioms axis_lt
#check @patch_nonempty
#print axioms patch_nonempty
#check @inversePatch_nonempty
#print axioms inversePatch_nonempty

end StressTensor.IsingIII.DoubleCone
end
