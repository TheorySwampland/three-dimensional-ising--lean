module

public import UniqueCFT.Lattice.Report.Polymer.Cover
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! The closed atomic ball for a table of complex readings. The
displayed letters are local to a charged cover. The remaining index
is unrestricted and may include an arbitrary hidden boundary. Costs
are added only after taking the full one-norm in the sampled letter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

abbrev Table (A X Y : Type) := (Site → A) → X → Y → ℂ

def Uses (S : Finset Site) (f : Table A X Y) :=
  ∀ a b, (∀ i ∈ S, a i = b i) → f a = f b

theorem Uses.mono {f : Table A X Y} (h : Uses S f) (hs : S ⊆ T) : Uses T f :=
  fun a b he => h a b fun i hi => he i (hs hi)

inductive Bound {A X Y : Type} [Fintype Y] (r : ℝ) (p : Site) (J : Finset Site) :
    Table A X Y → ℝ → Prop
  | zero : Bound r p J 0 0
  | atom {f : Table A X Y} {S : Finset Site} {m : ℕ} {C : ℝ}
      (cover : Cover p S m) (sites : J ⊆ S) (locality : Uses S f)
      (pos : 0 ≤ C) (size : ∀ a x, ∑ y, ‖f a x y‖ ≤ C) :
      Bound r p J f (r^m * C)
  | add {f g : Table A X Y} {C D : ℝ} (h : Bound r p J f C) (k : Bound r p J g D) :
      Bound r p J (f+g) (C+D)
  | mono {f : Table A X Y} {C D : ℝ} (h : Bound r p J f C) (le : C ≤ D) :
      Bound r p J f D
  | limit {f : Table A X Y} {C : ℝ} (g : ℕ → Table A X Y) (d : ℕ → ℝ)
      (bounds : ∀ k, Bound r p J (g k) (d k))
      (values : ∀ a x y, Tendsto (fun k => g k a x y) atTop (𝓝 (f a x y)))
      (cost : Tendsto d atTop (𝓝 C)) : Bound r p J f C

namespace Bound

variable [Fintype Y] {f g : Table A X Y}

theorem nonneg (h : Bound r p J f C) (hr : 0 ≤ r) : 0 ≤ C := by
  induction h with
  | zero => exact le_rfl
  | atom _ _ _ hp _ => exact mul_nonneg (pow_nonneg hr _) hp
  | add _ _ ih ig => exact add_nonneg ih ig
  | mono _ h ih => exact ih.trans h
  | limit _ _ _ _ ht ih => exact ge_of_tendsto ht (.of_forall ih)

theorem bound (h : Bound r p J f C) (hr : 1 ≤ r) (a : Site → A) (x : X) :
    ∑ y, ‖f a x y‖ ≤ C := by
  induction h with
  | zero => simp
  | atom _ _ _ hp hs => exact (hs a x).trans (le_mul_of_one_le_left hp (one_le_pow₀ hr))
  | add _ _ ih ig =>
    simp only [Pi.add_apply]
    exact (Finset.sum_le_sum fun y _ => norm_add_le _ _).trans
      ((Finset.sum_add_distrib).trans_le (add_le_add ih ig))
  | mono _ h ih => exact ih.trans h
  | limit g d _ hv ht ih =>
    exact le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun y _ => (hv a x y).norm)
      ht (.of_forall ih)

theorem weaken (h : Bound r p J f C) (hI : I ⊆ J) : Bound r p I f C := by
  induction h with
  | zero => exact .zero
  | atom hc hs hl hp hb => exact .atom hc (hI.trans hs) hl hp hb
  | add _ _ ih ig => exact ih.add ig
  | mono _ h ih => exact ih.mono h
  | limit g d _ hv ht ih => exact .limit g d ih hv ht

theorem smaller (h : Bound r p J f C) (ht : 0 ≤ t) (hr : t ≤ r) :
    Bound t p J f C := by
  induction h with
  | zero => exact .zero
  | atom hc hs hl hp hb =>
    exact (Bound.atom hc hs hl hp hb).mono (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ht hr _) hp)
  | add _ _ ih ig => exact ih.add ig
  | mono _ h ih => exact ih.mono h
  | limit g d _ hv hf ih => exact .limit g d ih hv hf

theorem scale (h : Bound r p J f C) (c : ℂ) :
    Bound r p J (c • f) (‖c‖ * C) := by
  induction h with
  | zero => simpa using (Bound.zero (A := A) (X := X) (Y := Y) (p := p) (J := J) (r := r))
  | @atom f S m C hc hs hl hp hb =>
    rw [mul_left_comm]
    refine .atom hc hs (fun a b he => congrArg (c • ·) (hl a b he))
      (mul_nonneg (norm_nonneg _) hp) ?_
    intro a x
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hb a x) (norm_nonneg _)
  | add _ _ ih ig => rw [smul_add,mul_add]; exact ih.add ig
  | mono _ h ih => exact ih.mono (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  | limit g d _ hv ht ih =>
    exact .limit (fun k => c • g k) (fun k => ‖c‖ * d k) ih
      (fun a x y => (hv a x y).const_mul c) (ht.const_mul _)

theorem neg (h : Bound r p J f C) : Bound r p J (-f) C := by
  simpa using h.scale (-1)

theorem sub (h : Bound r p J f C) (k : Bound r p J g D) :
    Bound r p J (f-g) (C+D) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem sum {ι : Type} (U : Finset ι) (g : ι → Table A X Y) (d : ι → ℝ)
    (h : ∀ i ∈ U, Bound r p J (g i) (d i)) :
    Bound r p J (∑ i ∈ U, g i) (∑ i ∈ U, d i) := by
  induction U using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i U hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Bound

end UniqueCFT.Report.Polymer
end
