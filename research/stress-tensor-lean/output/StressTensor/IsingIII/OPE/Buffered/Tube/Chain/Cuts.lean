module

public import StressTensor.IsingIII.RealTime.Chain.Cut

/-! Join two ordered words at a shared time plane. An empty word
contributes only that plane, so both endpoint identities still hold. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open QFTInfra.Foundation
open RealTime.Chain

variable {n m : ℕ} {X : Config 2 n} {Y : Config 2 m}
    {b : Fin (n + 1) → ℝ} {c : Fin (m + 1) → ℝ}

/-- Use the last cut of the left word at the common index. -/
def cuts_join (b : Fin (n + 1) → ℝ) (c : Fin (m + 1) → ℝ) : Fin (n + m + 1) → ℝ :=
  fun k => if hk : k.val ≤ n then b ⟨k.val, Nat.lt_succ_of_le hk⟩
    else c ⟨k.val - n, by omega⟩

private theorem join_before (b : Fin (n + 1) → ℝ) (c : Fin (m + 1) → ℝ)
    (k : Fin (n + m + 1)) (i : Fin (n + 1)) (hi : k.val = i.val) :
    cuts_join b c k = b i := by
  rw [cuts_join, dite_eq_left (show k.val ≤ n by omega)]
  exact congrArg b (Fin.ext hi)

private theorem join_after (he : b (Fin.last n) = c 0)
    (k : Fin (n + m + 1)) (j : Fin (m + 1)) (hj : k.val = n + j.val) :
    cuts_join b c k = c j := by
  unfold cuts_join
  split
  · have hz : j = 0 := Fin.ext (by change j.val = 0; omega)
    rw [hz, ← he]
    exact congrArg b (Fin.ext (by change k.val = n; omega))
  · exact congrArg c (Fin.ext (by change k.val - n = j.val; omega))

theorem cuts_join_left (_he : b (Fin.last n) = c 0) (i : Fin n) :
    cuts_join b c (i.castAdd m).castSucc = b i.castSucc ∧
    cuts_join b c (i.castAdd m).succ = b i.succ :=
  ⟨join_before b c (i.castAdd m).castSucc i.castSucc rfl,
    join_before b c (i.castAdd m).succ i.succ rfl⟩

theorem cuts_join_right (he : b (Fin.last n) = c 0) (j : Fin m) :
    cuts_join b c (j.natAdd n).castSucc = c j.castSucc ∧
    cuts_join b c (j.natAdd n).succ = c j.succ :=
  ⟨join_after he (j.natAdd n).castSucc j.castSucc rfl,
    join_after he (j.natAdd n).succ j.succ rfl⟩

theorem cuts_join_first (_he : b (Fin.last n) = c 0) : cuts_join b c 0 = b 0 :=
  join_before b c 0 0 rfl

theorem cuts_join_last (he : b (Fin.last n) = c 0) :
    cuts_join b c (Fin.last (n + m)) = c (Fin.last m) :=
  join_after he (Fin.last (n + m)) (Fin.last m) rfl

theorem between_join (hb : Between X (Equiv.refl _) b) (hc : Between Y (Equiv.refl _) c)
    (he : b (Fin.last n) = c 0) :
    Between (Fin.append X Y) (Equiv.refl _) (cuts_join b c) := by
  intro k
  rw [Equiv.refl_apply]
  cases k using Fin.addCases with
  | left i =>
    rw [Fin.append_left, (cuts_join_left he i).1, (cuts_join_left he i).2]
    exact hb i
  | right j =>
    rw [Fin.append_right, (cuts_join_right he j).1, (cuts_join_right he j).2]
    exact hc j

/-- A prescribed final cut for a word strictly before time `a`. -/
theorem exists_cuts_before (a : ℝ) (ht : StrictMono fun i => X i 0) (ha : ∀ i, X i 0 < a) :
    ∃ b : Fin (n + 1) → ℝ, Between X (Equiv.refl _) b ∧ b (Fin.last n) = a := by
  obtain ⟨b, hb⟩ := exists_cuts (q := X) (e := Equiv.refl _) ht
  refine ⟨Function.update b (Fin.last n) a, ?_, Function.update_self ..⟩
  intro i
  rw [Equiv.refl_apply, Function.update_of_ne (Fin.castSucc_ne_last _)]
  refine ⟨(hb i).1, ?_⟩
  by_cases hi : i.succ = Fin.last n
  · rw [hi, Function.update_self]
    exact ha i
  rw [Function.update_of_ne hi]
  exact (hb i).2

/-- A prescribed initial cut for a word strictly after time `a`. -/
theorem exists_cuts_after (a : ℝ) (ht : StrictMono fun i => X i 0) (ha : ∀ i, a < X i 0) :
    ∃ b : Fin (n + 1) → ℝ, Between X (Equiv.refl _) b ∧ b 0 = a := by
  obtain ⟨b, hb⟩ := exists_cuts (q := X) (e := Equiv.refl _) ht
  refine ⟨Function.update b 0 a, ?_, Function.update_self ..⟩
  intro i
  rw [Equiv.refl_apply, Function.update_of_ne (Fin.succ_ne_zero _)]
  refine ⟨?_, (hb i).2⟩
  by_cases hi : i.castSucc = 0
  · rw [hi, Function.update_self]
    exact ha i
  rw [Function.update_of_ne hi]
  exact (hb i).1

#check @cuts_join
#print axioms cuts_join
#check @cuts_join_left
#print axioms cuts_join_left
#check @cuts_join_right
#print axioms cuts_join_right
#check @cuts_join_first
#print axioms cuts_join_first
#check @cuts_join_last
#print axioms cuts_join_last
#check @between_join
#print axioms between_join
#check @exists_cuts_before
#print axioms exists_cuts_before
#check @exists_cuts_after
#print axioms exists_cuts_after

end StressTensor.IsingIII.OPE.Buffered.Tube
end
