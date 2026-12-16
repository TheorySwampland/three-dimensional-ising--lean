module

public import UniqueCFT.Analysis.Rigidity.Profile.Path
import Mathlib.Tactic.Ring

/-! A mixed difference of the coarse table is a sum of fine
differences. All fine terms start within a fixed number of grid steps
of the same node. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι V : Type*} [DecidableEq ι] [NormedAddCommGroup V]

def dilate (b : ℕ) (f : Grid ι → V) : Grid ι → V := fun x => f (b • x)

theorem diff_shift (l : List ι) (f : Grid ι → V) (z : Grid ι) :
    diff l (fun x => f (x+z)) = fun x => diff l f (x+z) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [diff_cons,ih]
    rw [add_right_comm x]

theorem diff_turn (i : ι) (l : List ι) (f : Grid ι → V) :
    diff (i::l) f = diff l (diff [i] f) := by
  rw [←diff_append]
  exact diff_perm (List.perm_append_comm (l₁ := [i]) (l₂ := l)) _

theorem diff_dilate (b : ℕ) (i : ι) (l : List ι) (f : Grid ι → V) (x : Grid ι) :
    diff (i::l) (dilate b f) x =
      ∑ a ∈ Finset.range b, diff l (dilate b (fun z => diff [i] f (z + a • step i))) x := by
  have he : diff [i] (dilate b f) = fun z =>
      ∑ a ∈ Finset.range b, dilate b (fun w => diff [i] f (w+a • step i)) z := by
    funext z
    change f (b • (z+step i)) - f (b • z) = _
    rw [smul_add]
    exact axis_sum f i _ _
  rw [diff_turn,he,diff_sum]

variable [NormedSpace ℝ V] {x : Grid ι} {b : ℕ} {v : V} {C : ℝ} {f : Grid ι → V}

theorem stretch (l : List ι)
    (h : ∀ y, Block (l.length*b) (b • x) y → ‖diff l f y - v‖ ≤ C) :
    ‖diff l (dilate b f) x - ((b:ℝ)^l.length) • v‖ ≤ (b:ℝ)^l.length*C := by
  induction l generalizing f with
  | nil =>
    simpa only [List.length_nil,pow_zero,one_smul,one_mul,diff,dilate] using
      h (b • x) (Block.refl _ _)
  | cons i l ih =>
    let g := fun (a : ℕ) (z : Grid ι) => diff [i] f (z+a • step i)
    have hu (a : ℕ) (ha : a ∈ Finset.range b) :
        ‖diff l (dilate b (g a)) x - ((b:ℝ)^l.length) • v‖ ≤ (b:ℝ)^l.length*C := by
      apply ih
      intro y hy
      rw [show g a = fun z => diff [i] f (z+a • step i) from rfl,diff_shift,←diff_turn]
      apply h
      rw [List.length_cons,Nat.succ_mul]
      exact hy.trans ((Block.axis y i a).mono (Finset.mem_range.mp ha).le)
    have he : ((b:ℝ)^(i::l).length) • v =
        ∑ _a ∈ Finset.range b, ((b:ℝ)^l.length) • v := by
      rw [Finset.sum_const,Finset.card_range,List.length_cons,pow_succ',mul_smul,
        Nat.cast_smul_eq_nsmul]
    rw [diff_dilate,he,←Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hu).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,List.length_cons,pow_succ',mul_assoc]

end UniqueCFT.Rigidity.Profile
end
