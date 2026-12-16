module

public import UniqueCFT.Lattice.Report.Polymer.Boundary
public import UniqueCFT.Lattice.Report.Polymer.Footprint
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring

/-! Exponential perturbations from a family of charged factors. The
budget is additive and accounts only for contacts with the cavity. -/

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

variable {w v : Density A H}

def expense (g : Gate A H) (i : Site) :=
  if ¬ Disjoint g.sites (around i 3) then g.cost else 0

def Built (w : Density A H) (C : ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (G : ι → Gate A H), Valid G Finset.univ ∧
    (∀ i, ∑ j, expense (G j) i ≤ C) ∧ w = active G Finset.univ

omit [∀ i, Fintype (H i)] in
theorem Built.mono (h : Built w C) (he : C ≤ D) : Built w D := by
  obtain ⟨ι,F,G,hv,hb,he'⟩ := h
  exact ⟨ι,F,G,hv,fun i => (hb i).trans he,he'⟩

omit [∀ i, Fintype (H i)] in
theorem Built.product (h : Built w C) (k : Built v D) : Built (w*v) (C+D) := by
  obtain ⟨α,F,G,hv,hb,rfl⟩ := h
  obtain ⟨β,K,L,hu,ha,rfl⟩ := k
  refine ⟨α ⊕ β,inferInstance,Sum.elim G L,?_,?_,?_⟩
  · intro j _
    cases j with
    | inl j => exact hv _ (Finset.mem_univ j)
    | inr j => exact hu _ (Finset.mem_univ j)
  · intro i
    rw [Fintype.sum_sum_type]
    exact add_le_add (hb i) (ha i)
  · funext a x
    simp only [Pi.mul_apply,active,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr]

omit [∀ i, Fintype (H i)] in
theorem Built.admit (h : Built w C) (hc : C ≤ gap/8) :
    ∃ (ι : Type) (G : ι → Gate A H) (U : Finset ι),
      Light G U ∧ Valid G U ∧ w = active G U := by
  obtain ⟨ι,F,G,hv,hb,he⟩ := h
  refine ⟨ι,G,Finset.univ,?_,hv,he⟩
  intro i
  rw [touched,Finset.sum_filter]
  exact (hb i).trans hc

def exponential (S : Finset Site) (m : ℕ) (w : Density A H) (C : ℝ)
    (hc : 0 ≤ C) (hu : C ≤ 1) (hs : Density.Supported S w)
    (hb : ∀ a x, ‖w a x‖ ≤ C) (ht : ∀ i ∈ S, Cover i S m) : Gate A H where
  sites := S
  length := m
  size := 2*C
  nonneg := by positivity
  value a x := Complex.exp (w a x) - 1
  norm a x := (Complex.norm_exp_sub_one_le ((hb a x).trans hu)).trans
    (mul_le_mul_of_nonneg_left (hb a x) (by norm_num))
  localize _ _ _ _ ha he := congrArg (fun z => Complex.exp z - 1) (hs _ _ _ _ ha he)
  cover := ht

omit [∀ i, Fintype (H i)] in
theorem cost_bound (g : Gate A H) : g.cost ≤ κ^g.length * g.size := by
  by_cases he : g.sites.Nonempty
  · obtain ⟨j,hj⟩ := he
    have hh := (g.cover j hj).count
    unfold cost κ
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ budget_gt.le hh) (pow_nonneg (zero_le_one.trans radius_gt.le) _)) g.nonneg
  · have hh : g.sites.card ≤ 729 * g.length :=
      (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp he)).le.trans (Nat.zero_le _)
    unfold cost κ
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ budget_gt.le hh) (pow_nonneg (zero_le_one.trans radius_gt.le) _)) g.nonneg

end Gate

end UniqueCFT.Report.Polymer
end
