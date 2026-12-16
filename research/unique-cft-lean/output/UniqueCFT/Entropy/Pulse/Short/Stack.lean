module

public import UniqueCFT.Entropy.Pulse.Short.Fee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum of all short-edge payments by finite inclusion additivity.
The only extensive term is linear in the selected length U. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {N : Net H} {R : ℝ}
    {r : RailSchedule N Ω R} {v : Vacuum Ω} {G : ℝ → ℝ}
    {L m δ U C : ℝ} {n : ℕ} {i j : Rails.GuardedPair (2*R) L} {f : ℝ → ℝ}

def bill (R : ℝ) (G : ℝ → ℝ) (n : ℕ) (L U C δ : ℝ) :=
  total R G n / ((2*R)/2^n) * (4*U) +
    ((128+192*C)/fraction n)*tail R G n L + endFee R G n C δ

private theorem run_bound (v : Vacuum Ω) (r : RailSchedule N Ω R)
    (i : Rails.GuardedPair (2*R) L) (p : ℕ → Drop L) (a : ℕ → ℝ) (k : ℕ)
    (h : ∀ j < k,
      ((r.windows L).family v).cost ((p j).move (Drop.run i p j)) (Drop.run i p j) ≤ a j) :
    ((r.windows L).family v).cost (Drop.run i p k) i ≤ ∑ j ∈ Finset.range k, a j := by
  let F := (r.windows L).family v
  induction k with
  | zero =>
    have he := F.cost_add v (le_refl i) (le_refl i)
    change F.cost i i ≤ _
    rw [Finset.range_zero,Finset.sum_empty]
    linarith only [he]
  | succ k ih =>
    change F.cost ((p k).move (Drop.run i p k)) i ≤ _
    rw [F.cost_add v ((p k).le _) (Drop.run_le i p k),Finset.sum_range_succ,add_comm]
    exact add_le_add (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h k (Nat.lt_succ_self _))

theorem Budget.settled (b : Budget r v G) (t : Tracks i.val (fraction n) m)
    (hf : UnitSlope f) (hu : 0 ≤ U) (ht : Narrow t.top f U) (hb : Narrow t.bottom (-f) U)
    (hc : 0 ≤ C) (hd : 0 < δ) (hδ : δ ≤ (2*R)/2^n) (he : ∃ d : ℕ, δ = (2*R)/2^d)
    (k : ℕ) :
    ((r.windows L).family v).cost (t.settle hf hc hd k) i ≤ bill R G n L U C δ := by
  let F := (r.windows L).family v
  have hR : 0 < R := by linarith only [i.val.pos]
  let g := Geometry.Pulse.Short.gauge i.val.pos n
  let q := Drop.run i (t.early hf) k
  let w := t.midway hf hc k
  have hq : q ≤ i := Drop.run_le _ _ _
  have hw : w ≤ q := Drop.run_le _ _ _
  have hz : t.settle hf hc hd k ≤ w := Drop.le _ _
  have h₁ : F.cost q i ≤ total R G n / ((2*R)/2^n) * (4*U) +
      (128/fraction n)*tail R G n L := by
    refine (run_bound v r i (t.early hf) (fun j => quote G (g j) L U 128) k
      (fun j _ => b.early_fee t hf hu ht hb j (t.le_base hf le_rfl))).trans ?_
    exact b.sum_cost hR n k i.val.length hu (show (0:ℝ) ≤ 128 by norm_num)
  have h₂ : F.cost w q ≤ total R G n / ((2*R)/2^n) * (4*0) +
      (192*C/fraction n)*tail R G n L := by
    refine (run_bound v r q (t.late hc) (fun j => quote G (g j) L 0 (192*C)) k ?_).trans ?_
    · intro j hj
      exact b.late_fee t hf hc j ((Drop.run_le _ _ _).trans (t.le_base hf hj.le))
    · exact b.sum_cost hR n k i.val.length le_rfl (show 0 ≤ 192*C by positivity)
  have h₃ : F.cost (t.settle hf hc hd k) w ≤ endFee R G n C δ :=
    b.end_fee t hc hd hδ he (t.midway_le hf hc k)
  change F.cost _ i ≤ _
  rw [F.cost_add v hz (t.midway_le hf hc k),F.cost_add v hw hq]
  exact (add_le_add h₃ (add_le_add h₂ h₁)).trans_eq (by unfold bill; ring)

end UniqueCFT.Entropy.Pulse.Short
end
