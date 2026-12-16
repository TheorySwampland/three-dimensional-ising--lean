module

public import UniqueCFT.Lattice.Report.Polymer.Payment
import Mathlib.Tactic.Ring

/-! Sampling the monomials supported on a group of gates meeting a
fixed cavity. The sampling charge is paid before summing the expansion. -/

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

variable (G : ι → Gate A H) {w : Density A H} {f : Table A (HiddenState H) Y}

def insertTerm (U : Finset ι) (f : Table A (HiddenState H) Y) : Table A (HiddenState H) Y :=
  fun a x y => term G U a x * f a x y

def residual (U : Finset ι) (f : Table A (HiddenState H) Y) :=
  ∑ V ∈ U.powerset.erase ∅, insertTerm G V f

omit [∀ i, Fintype (H i)] in
theorem expand (U : Finset ι) (f : Table A (HiddenState H) Y) (a : Site → A)
    (x : HiddenState H) (y : Y) :
    active G U a x * f a x y = f a x y + residual G U f a x y := by
  rw [active_expand,add_mul,one_mul,Finset.sum_mul]
  simp only [residual,Finset.sum_apply,insertTerm]

omit [∀ i, Fintype (H i)] in
theorem insert_local (U : Finset ι) (hl : Local S f) :
    Local (S ∪ union G U) (insertTerm G U f) := by
  intro a x y he
  funext z
  exact congrArg₂ (· * ·) (term_supported G U a a x y (fun _ _ => rfl)
    (fun _ hj => he _ (Finset.mem_union_right _ hj)))
    (congrFun (hl a x y (fun _ hj => he _ (Finset.mem_union_left _ hj))) z)

omit [∀ i, Fintype (H i)] in
theorem insert_uses (U : Finset ι) (hl : Uses S f) :
    Uses (S ∪ union G U) (insertTerm G U f) := by
  intro a b he
  funext x z
  exact congrArg₂ (· * ·) (term_supported G U a b x x
    (fun _ hj => he _ (Finset.mem_union_right _ hj)) (fun _ _ => rfl))
    (congrFun (congrFun (hl a b (fun _ hj => he _ (Finset.mem_union_left _ hj))) x) z)

variable [Fintype Y]

omit [∀ i, Fintype (H i)] in
theorem insert_size (U : Finset ι) (hb : ∀ a x, ∑ y, ‖f a x y‖ ≤ 1) (a x) :
    ∑ y, ‖insertTerm G U f a x y‖ ≤ ∏ j ∈ U, (G j).size := by
  simp only [insertTerm,norm_mul,← Finset.mul_sum]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb a x)).trans (term_norm G U a x)

theorem term_estimate (h : Density.Regular w I radius budget)
    (ht : ∀ j ∈ U, ¬ Disjoint (G j).sites (around i 3))
    (hl : Local (around i 3) f) (ha : Uses (around i 3) f)
    (hb : ∀ a x, ∑ y, ‖f a x y‖ ≤ 1) :
    Bound radius i ∅ (w.expect I (insertTerm G U f)) (price G U) := by
  let S := around i 3 ∪ union G U
  have h' : Bound radius i S (insertTerm G U f)
      (radius^(8 + ∑ j ∈ U, (G j).length) * ∏ j ∈ U, (G j).size) :=
    Bound.atom (cover_all G ht) (Finset.Subset.refl _) (insert_uses G U ha)
      (Finset.prod_nonneg fun j _ => (G j).nonneg) (insert_size G U hb)
  have hu := h.sample (zero_le_one.trans radius_gt.le) budget_gt.le (Finset.Subset.refl _)
    (insert_local G U hl) h' (Finset.card_le_card Finset.inter_subset_right)
  exact (hu.weaken (Finset.empty_subset _)).mono (price_cover G U i)

theorem residual_estimate (h : Density.Regular w I radius budget)
    (ht : ∀ j ∈ U, ¬ Disjoint (G j).sites (around i 3))
    (hu : ∑ j ∈ U, (G j).cost ≤ gap/8)
    (hl : Local (around i 3) f) (ha : Uses (around i 3) f)
    (hb : ∀ a x, ∑ y, ‖f a x y‖ ≤ 1) :
    Bound radius i ∅ (w.expect I (residual G U f)) gap := by
  rw [residual,Density.expect_sum]
  refine (Bound.sum _ _ (price G) ?_).mono (payment G hu)
  exact fun V hv => term_estimate G h
    (fun j hj => ht j (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hv) hj)) hl ha hb

end Gate

end UniqueCFT.Report.Polymer
end
