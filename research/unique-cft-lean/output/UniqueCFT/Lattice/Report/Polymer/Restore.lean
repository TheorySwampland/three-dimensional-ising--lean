module

public import UniqueCFT.Lattice.Report.Polymer.Term
public import UniqueCFT.Lattice.Report.Polymer.Divide
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Restore all gates meeting a cavity. A single common denominator
is used for every hidden letter, including the center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

variable {H : Site → Type} [∀ i, Fintype (H i)] {a b : Site → A} {u v : HiddenState H}

variable {ι : Type} {U V : Finset ι}

namespace Gate

variable (G : ι → Gate A H) {w : Density A H}

def correction (U : Finset ι) (w : Density A H) (I : Finset Site) :=
  w.expect I (residual G U (fun _ _ (_ : Unit) => 1))

theorem correction_eq (U : Finset ι) (w : Density A H) (h : w.Live I)
    (a : Site → A) (x : HiddenState H) :
    1 + correction G U w I a x () = (w * active G U).mass I a x / w.mass I a x := by
  have he : active G U a = fun z => 1 + residual G U (fun _ _ (_ : Unit) => 1) a z () := by
    funext z
    exact (mul_one _).symm.trans (expand G U (fun _ _ (_ : Unit) => 1) a z ())
  conv_lhs => lhs; rw [← div_self (h a x)]
  rw [correction,Density.expect,← add_div]
  refine congrArg (· / _) ?_
  rw [Density.mass,Density.mass,Pi.mul_apply,he]
  simp only [total,Pi.mul_apply,mul_add,mul_one,Finset.sum_add_distrib]

theorem correction_bound (h : w.Regular I radius budget)
    (ht : ∀ j ∈ U, ¬ Disjoint (G j).sites (around i 3))
    (hu : ∑ j ∈ U, (G j).cost ≤ gap/8) :
    Bound radius i ∅ (correction G U w I) gap :=
  residual_estimate G h ht hu (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => by simp)

theorem restore_live (h : w.Regular I radius budget)
    (ht : ∀ j ∈ U, ¬ Disjoint (G j).sites (around i 3))
    (hu : ∑ j ∈ U, (G j).cost ≤ gap/8) :
    (w * active G U).Live I := by
  intro a x
  have hs := (correction_bound G h ht hu).denominator radius_gt.le gap_lt a x
  rw [correction_eq G U w (h.live _ (Finset.Subset.refl _))] at hs
  exact fun e => hs (by rw [e,zero_div])

theorem restore_identity (f : Table A (HiddenState H) Y)
    (h : w.Live I) (hv : (w * active G U).Live I) (a : Site → A) (x : HiddenState H) (y : Y) :
    (1 + correction G U w I a x ()) * (w * active G U).expect I f a x y =
      (w.expect I f + w.expect I (residual G U f)) a x y := by
  rw [correction_eq G U w h,Density.expect,mul_comm,div_mul_div_cancel₀ (hv a x)]
  simp only [Pi.add_apply,Density.expect,← add_div]
  apply congrArg (· / _)
  simp only [Pi.mul_apply,mul_assoc,expand,mul_add,total_add]

omit [∀ i, Fintype (H i)] in
private theorem point_local (i : Site) :
    Local (around i 3) (Density.point i : Table A (HiddenState H) (H i)) := by
  intro a x y h
  have hi : i ∈ around i 3 := mem_around.mpr (by
    rw [sub_self,ConstructiveQFT.Model.Ising3D.ScalingLimit.latticeRadius_eq_zero.mpr rfl]; decide)
  funext z
  simp only [Density.point,h i hi]

private theorem point_bound (i : Site) (a : Site → A) (x : HiddenState H) :
    ∑ y, ‖Density.point i a x y‖ ≤ 1 := by
  rw [Finset.sum_eq_single (x i)]
  · simp [Density.point]
  · intro y _ he; simp [Density.point,Ne.symm he]
  · simp

theorem restore_bound (h : w.Regular I radius budget)
    (ht : ∀ j ∈ U, ¬ Disjoint (G j).sites (around i 3))
    (hu : ∑ j ∈ U, (G j).cost ≤ gap/8) (hi : i ∈ I)
    (hl : Bound radius i ∅ (w.field I i) (leading budget)) :
    Bound radius i ∅ ((w * active G U).field I i) budget := by
  have h₁ := correction_bound G h ht hu
  have h₂ := residual_estimate G h ht hu (point_local i) (fun _ _ _ => rfl) (point_bound i)
  rw [← Density.expect_point w hi] at hl
  rw [← Density.expect_point _ hi]
  exact (hl.add h₂).divide h₁ radius_gt.le gap_lt (zero_le_one.trans budget_gt.le)
    leading_margin (restore_identity G _ (h.live _ (Finset.Subset.refl _)) (restore_live G h ht hu))

end Gate

end UniqueCFT.Report.Polymer
end
