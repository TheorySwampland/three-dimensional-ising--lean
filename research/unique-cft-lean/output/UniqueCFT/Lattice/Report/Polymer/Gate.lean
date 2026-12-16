module

public import UniqueCFT.Lattice.Report.Polymer.Finite
import Mathlib.Tactic.Ring

/-! Multiplicative perturbations indexed by their finite supports.
Closing an entire group of gates preserves the same per-site budget. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

variable {H : Site → Type} [∀ i, Fintype (H i)] {a b : Site → A} {u v : HiddenState H}

variable {ι : Type} {U V : Finset ι}

structure Gate (A : Type) (H : Site → Type) where
  sites : Finset Site
  length : ℕ
  value : Density A H
  size : ℝ
  nonneg : 0 ≤ size
  norm : ∀ a x, ‖value a x‖ ≤ size
  localize : Density.Supported sites value
  cover : ∀ i ∈ sites, Cover i sites length

namespace Gate

variable (g : Gate A H)

def cost := radius^g.length * budget^g.sites.card * g.size

omit [∀ i, Fintype (H i)] in
theorem cost_nonneg : 0 ≤ g.cost :=
  mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans radius_gt.le) _)
    (pow_nonneg (zero_le_one.trans budget_gt.le) _)) g.nonneg

variable (G : ι → Gate A H)

def union (U : Finset ι) := U.biUnion fun j => (G j).sites

def touched (U : Finset ι) (S : Finset Site) :=
  U.filter fun j => ¬ Disjoint (G j).sites S

def active (U : Finset ι) : Density A H := fun a x => ∏ j ∈ U, ((G j).value a x + 1)

def term (U : Finset ι) : Density A H := fun a x => ∏ j ∈ U, (G j).value a x

omit [∀ i, Fintype (H i)] in
theorem active_supported (U : Finset ι) : Density.Supported (union G U) (active G U) := by
  intro a b x y ha hx
  exact Finset.prod_congr rfl fun j hj =>
    congrArg (· + 1) (((G j).localize.mono (T := union G U)
      fun _ hi => Finset.mem_biUnion.mpr ⟨j,hj,hi⟩) a b x y ha hx)

omit [∀ i, Fintype (H i)] in
theorem term_supported (U : Finset ι) : Density.Supported (union G U) (term G U) := by
  intro a b x y ha hx
  exact Finset.prod_congr rfl fun j hj => ((G j).localize.mono (T := union G U)
    fun _ hi => Finset.mem_biUnion.mpr ⟨j,hj,hi⟩) a b x y ha hx

omit [∀ i, Fintype (H i)] in
theorem term_norm (U : Finset ι) (a : Site → A) (x : HiddenState H) :
    ‖term G U a x‖ ≤ ∏ j ∈ U, (G j).size := by
  rw [term,norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => (G j).norm a x

omit [∀ i, Fintype (H i)] in
theorem outside (U : Finset ι) (S : Finset Site) :
    Density.Independent S (active G (U \ touched G U S)) := by
  intro a x y he
  refine active_supported G _ _ _ _ _ (fun _ _ => rfl) ?_
  intro i hi
  obtain ⟨j,hj,hj'⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨hu,hv⟩ := Finset.mem_sdiff.mp hj
  exact he i fun hi' => hv (Finset.mem_filter.mpr
    ⟨hu,Finset.not_disjoint_iff.mpr ⟨i,hj',hi'⟩⟩)

omit [∀ i, Fintype (H i)] in
theorem active_split (hv : V ⊆ U) :
    active G U = active G (U \ V) * active G V :=
  funext fun _ => funext fun _ => (Finset.prod_sdiff hv).symm

omit [∀ i, Fintype (H i)] in
theorem active_expand (U : Finset ι) (a : Site → A) (x : HiddenState H) :
    active G U a x = 1 + ∑ V ∈ U.powerset.erase ∅, term G V a x := by
  rw [active,Finset.prod_add_one,← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _),
    Finset.prod_empty]
  rfl

omit [∀ i, Fintype (H i)] in
theorem cover_all (ht : ∀ j ∈ U, ¬ Disjoint (G j).sites (around i 3)) :
    Cover i (around i 3 ∪ union G U) (8 + ∑ j ∈ U, (G j).length) := by
  induction U using Finset.induction_on with
  | empty =>
    simpa [union] using core_cover i
  | insert j U hj ih =>
    obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp (ht j (Finset.mem_insert_self _ _))
    have hc := (ih fun k hk => ht k (Finset.mem_insert_of_mem hk)).attach
      (Finset.mem_union_left _ hx') ((G j).cover _ hx)
    rw [Finset.sum_insert hj,add_comm (G j).length,← add_assoc]
    have hh : union G (insert j U) = union G U ∪ (G j).sites := by
      ext x
      simp [union,or_comm]
    rw [hh,← Finset.union_assoc]
    exact hc

end Gate

end UniqueCFT.Report.Polymer
end
