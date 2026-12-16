module

public import UniqueCFT.Lattice.Report.Polymer.Gate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A quantitative smallness condition on the open gates. The price
of each nonempty term includes sampling all affected hidden cells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

variable {H : Site → Type} [∀ i, Fintype (H i)] {a b : Site → A} {u v : HiddenState H}

variable {ι : Type} {U V : Finset ι}

private theorem expansion_bound {f : ι → ℝ} (hf : ∀ i ∈ U, 0 ≤ f i)
    (hu : ∑ i ∈ U, f i ≤ 1/2) :
    (∏ i ∈ U, (f i + 1)) ≤ 1 + 2 * ∑ i ∈ U, f i := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert i U hi ih =>
    rw [Finset.sum_insert hi] at hu
    have hp := hf i (Finset.mem_insert_self _ _)
    have h : ∑ j ∈ U, f j ≤ 1/2 := (le_add_of_nonneg_left hp).trans hu
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    refine (mul_le_mul_of_nonneg_left (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) h)
      (add_nonneg hp zero_le_one)).trans ?_
    nlinarith only [h,hp]

namespace Gate

variable (G : ι → Gate A H)

def Light (G : ι → Gate A H) (U : Finset ι) :=
  ∀ i : Site, ∑ j ∈ touched G U (around i 3), (G j).cost ≤ gap/8

omit [∀ i, Fintype (H i)] in
theorem Light.mono {G : ι → Gate A H} (h : Light G U) (hv : V ⊆ U) : Light G V :=
  fun i => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hv)
    (fun j _ _ => (G j).cost_nonneg)).trans (h i)

def price (G : ι → Gate A H) (U : Finset ι) :=
  budget^343 * radius^8 * ∏ j ∈ U, (G j).cost

omit [∀ i, Fintype (H i)] in
theorem payment (hu : ∑ j ∈ U, (G j).cost ≤ gap/8) :
    ∑ V ∈ U.powerset.erase ∅, price G V ≤ gap := by
  have hh := expansion_bound (f := fun j => (G j).cost)
    (fun j _ => (G j).cost_nonneg) (hu.trans (by norm_num [gap]))
  rw [Finset.prod_add_one,
    ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset U),Finset.prod_empty] at hh
  have hu' := (le_of_add_le_add_left hh).trans
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
  unfold price
  rw [← Finset.mul_sum]
  have hr : radius^8 ≤ 2 := radius_bound.trans (by norm_num)
  refine (mul_le_mul (mul_le_mul budget_bound hr (by positivity) (by norm_num)) hu'
    (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun j _ => (G j).cost_nonneg)
    (by norm_num)).trans_eq ?_
  ring

omit [∀ i, Fintype (H i)] in
theorem price_cover (G : ι → Gate A H) (U : Finset ι) (i : Site) :
    budget^(around i 3 ∪ union G U).card *
      (radius^(8 + ∑ j ∈ U, (G j).length) * ∏ j ∈ U, (G j).size) ≤ price G U := by
  have hh : (around i 3 ∪ union G U).card ≤ 343 + ∑ j ∈ U, (G j).sites.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (around_card i) Finset.card_biUnion_le)
  have hr := zero_le_one.trans radius_gt.le
  have hs : 0 ≤ ∏ j ∈ U, (G j).size := Finset.prod_nonneg fun j _ => (G j).nonneg
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ budget_gt.le hh)
    (mul_nonneg (pow_nonneg hr _) hs)).trans_eq ?_
  simp only [price,cost,Finset.prod_mul_distrib,pow_add,Finset.prod_pow_eq_pow_sum]
  ring

end Gate

end UniqueCFT.Report.Polymer
end
