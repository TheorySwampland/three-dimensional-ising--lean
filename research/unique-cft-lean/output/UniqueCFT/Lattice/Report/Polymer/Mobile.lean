module

public import UniqueCFT.Lattice.Report.Polymer.Route
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Ordered fine increments give a light family of complex gates in
the coarse hidden representation. The budget is uniform in the fine
record length and in the size of the hidden alphabet. -/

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

def Price (n : ℕ) (r C : ℝ) : Prop :=
  ∀ (A : Type) (b : Piece A) (I : Finset Site) (i : Site),
    (∑ k ∈ I, if ¬ Disjoint (footprint n b.sites k) (around i 3)
      then κ^(Polymer.length n b.length) * b.size else 0) ≤ C * b.cost r

def mobile (d : Reader n A H) (o : A) (I : Finset Site) (i : Site)
    (hn : 16 ≤ n) (b : Piece A) (hb : 2*b.size ≤ 1) : Gate A H :=
  exponential (footprint n b.sites i) (Polymer.length n b.length)
    (fun _ x => increment b.value o i (collect d I o x)) (2*b.size)
    (mul_nonneg zero_le_two b.nonneg) hb (b.effect d o I i)
    (fun _ _ => b.increment_bound o _ _) (fun _ hi => b.cover.footprint hn i hi)

omit [∀ i, Fintype (H i)] in
theorem mobile_control (d : Reader n A H) (o : A) (I : Finset Site)
    (hn : 16 ≤ n) (b : Piece A) (hb : 2*b.size ≤ 1) (i : Site) (hp : Price n r C) :
    ∑ k : ↥I, expense (mobile d o I k.val hn b hb) i ≤ 4 * (C * b.cost r) := by
  let g := fun k => if ¬ Disjoint (footprint n b.sites k) (around i 3)
    then κ^(Polymer.length n b.length) * b.size else 0
  have he : (∑ k : ↥I, g k.val) ≤ C * b.cost r :=
    (Finset.sum_coe_sort I g).trans_le (hp A b I i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h : ¬ Disjoint (footprint n b.sites k.val) (around i 3)
  · rw [expense,ite_eq_left (show ¬ Disjoint (mobile d o I k.val hn b hb).sites _ from h)]
    refine (cost_bound _).trans_eq ?_
    change κ^(Polymer.length n b.length)*(2*(2*b.size)) = 4*g k.val
    rw [show g k.val = _ from ite_eq_left h]
    ring
  · rw [expense,ite_eq_right (show ¬¬ Disjoint (mobile d o I k.val hn b hb).sites _ from h)]
    simp only [g,ite_eq_right h,mul_zero,le_refl]

omit [∀ i, Fintype (H i)] in
theorem mobile_built [Fintype A] (d : Reader n A H) (o : A) (m : ℕ)
    (hn : 16 ≤ n) (hr : 1 < r) (hC : 0 ≤ C) (hp : Price n r C)
    {f : (Site → A) → ℂ} (h : Controlled r f K) (hk : K < D) (hd : D ≤ 1/2) :
    Built (fun (_ : Site → A) x => Complex.exp (score f o (box m) (collect d (box m) o x)))
      (4 * (C * D)) := by
  obtain ⟨ι,F,P,hb,he⟩ := h.realizes (zero_lt_one.trans hr) o (2*m) hk
  have hu (j : ι) : 2*(P j).size ≤ 1 := by
    have h₁ : (P j).size ≤ (P j).cost r :=
      le_mul_of_one_le_left (P j).nonneg (one_le_pow₀ hr.le)
    have h₂ := Finset.single_le_sum (f := fun k => (P k).cost r)
      (fun _ _ => Piece.cost_nonneg (zero_lt_one.trans hr).le _) (Finset.mem_univ j)
    linarith only [h₁,h₂,hb,hd]
  let G : ι × ↥(box m) → Gate A H :=
    fun j => mobile d o (box m) j.2.val hn (P j.1) (hu j.1)
  have hg (j) (a : Site → A) (x : HiddenState H) :
      (G j).value a x + 1 =
        Complex.exp (increment (P j.1).value o j.2.val (collect d (box m) o x)) :=
    sub_add_cancel _ _
  refine ⟨ι × ↥(box m),inferInstance,G,fun j _ a x => by rw [hg]; exact Complex.exp_ne_zero _,?_,?_⟩
  · intro i
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun j _ => mobile_control d o _ hn _ (hu j) i hp).trans ?_
    rw [← Finset.mul_sum,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hC) (by norm_num)
  · funext a x
    rw [score_sum d o x P he,active,Fintype.prod_prod_type]
    simp only [hg,Complex.exp_sum]

end Gate

end UniqueCFT.Report.Polymer
end
