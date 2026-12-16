module

public import UniqueCFT.Lattice.Report.Polymer.Bound
import Mathlib.Tactic.Ring

/-! Repeated hidden sampling on a common support. The one-norm is
taken before each next sample, so the alphabet size does not enter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

variable [Fintype Y] [Fintype Z] {f : Table A X Y} {g : Table A X Z}

def mean (f : Table A X Y) (u : X → Y → X) (g : Table A X Z) : Table A X Z :=
  fun a x z => ∑ y, f a x y * g a (u x y) z

theorem mean_bound (u : X → Y → X) (hf : ∀ a x, ∑ y, ‖f a x y‖ ≤ C)
    (hg : ∀ a x, ∑ z, ‖g a x z‖ ≤ D) (hd : 0 ≤ D) (a : Site → A) (x : X) :
    ∑ z, ‖mean f u g a x z‖ ≤ C * D := by
  unfold mean
  refine (Finset.sum_le_sum fun _ _ => norm_sum_le _ _).trans ?_
  rw [Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf a x) hd)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [norm_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hg a _) (norm_nonneg _)

omit [Fintype Z] in
theorem mean_add_left (f f' : Table A X Y) (u : X → Y → X) (g : Table A X Z) :
    mean (f+f') u g = mean f u g + mean f' u g := by
  funext a x z
  simp only [mean,Pi.add_apply,add_mul,Finset.sum_add_distrib]

omit [Fintype Z] in
theorem mean_add_right (f : Table A X Y) (u : X → Y → X) (g g' : Table A X Z) :
    mean f u (g+g') = mean f u g + mean f u g' := by
  funext a x z
  simp only [mean,Pi.add_apply,mul_add,Finset.sum_add_distrib]

private theorem Bound.atom_mean (u : X → Y → X)
    (hi : i ∈ insert p J) (hr : 0 ≤ r)
    (hc : Cover i S m) (hf : Uses S f)
    (hp : 0 ≤ C) (hs : ∀ a x, ∑ y, ‖f a x y‖ ≤ C)
    (hg : Bound r p J g D) :
    Bound r p J (mean f u g) (r^m * C * D) := by
  induction hg with
  | zero =>
    have he : mean f u (0 : Table A X Z) = 0 := by funext a x z; simp [mean]
    rw [he,mul_zero]
    exact .zero
  | @atom g T n D ht hJ hl hd hb =>
    have hi' : i ∈ insert p T := Finset.insert_subset_insert p hJ hi
    have hu := ht.root.attach hi' hc
    have hg : Uses (insert p T ∪ S) g :=
      hl.mono ((Finset.subset_insert _ _).trans Finset.subset_union_left)
    have hf' : Uses (insert p T ∪ S) f := hf.mono Finset.subset_union_right
    rw [show r^m * C * (r^n * D) = r^(n+m) * (C*D) by rw [pow_add]; ring]
    refine .atom hu (hJ.trans ((Finset.subset_insert _ _).trans Finset.subset_union_left)) ?_
      (mul_nonneg hp hd) (mean_bound u hs hb hd)
    intro a b he
    funext x z
    simp only [mean,hf' a b he,hg a b he]
  | add _ _ ih ig =>
    rw [mean_add_right,mul_add]
    exact ih.add ig
  | mono _ h ih => exact ih.mono (mul_le_mul_of_nonneg_left h (by positivity))
  | limit g d _ hv ht ih =>
    exact .limit (fun k => mean f u (g k)) (fun k => r^m*C*d k) ih
      (fun a x _ => tendsto_finsetSum _ fun y _ => (hv a (u x y) _).const_mul _)
      (ht.const_mul _)

theorem Bound.average (h : Bound r i I f C) (hg : Bound r p J g D)
    (hr : 0 ≤ r) (hi : i ∈ insert p J) (u : X → Y → X) :
    Bound r p J (mean f u g) (C*D) := by
  induction h with
  | zero =>
    have he : mean (0 : Table A X Y) u g = 0 := by funext a x z; simp [mean]
    rw [he,zero_mul]
    exact .zero
  | atom hc _ hl hp hb => exact Bound.atom_mean u hi hr hc hl hp hb hg
  | add _ _ ih ig =>
    rw [mean_add_left,add_mul]
    exact ih.add ig
  | mono _ h ih => exact ih.mono (mul_le_mul_of_nonneg_right h (hg.nonneg hr))
  | limit f d _ hv ht ih =>
    exact .limit (fun k => mean (f k) u g) (fun k => d k*D) ih
      (fun a x _ => tendsto_finsetSum _ fun y _ => (hv a x y).mul_const _)
      (ht.mul_const _)

def times (f : Table A X Unit) (g : Table A X Z) : Table A X Z :=
  fun a x z => f a x () * g a x z

theorem Bound.times {b : Table A X Unit} (hb : Bound r p I b C) (hg : Bound r p J g D)
    (hr : 0 ≤ r) : Bound r p J (times b g) (C*D) := by
  have he : Polymer.times b g = mean b (fun x _ => x) g := by
    funext a x z
    simp [Polymer.times,mean]
  rw [he]
  exact hb.average hg hr (Finset.mem_insert_self _ _) _

end UniqueCFT.Report.Polymer
end
