module

public import UniqueCFT.Lattice.Report.Polymer.Scalar
public import Mathlib.Analysis.Normed.Group.Seminorm
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! The complex space of rooted polymer readings. Its norm is the
least cost of an atomic representation. The infimum is attained by
the sequential closure built into the definition of the atomic ball. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Set
open scoped Classical Topology

variable {A : Type} {r C : ℝ}

def domain (A : Type) (r : ℝ) : Submodule ℂ ((Site → A) → ℂ) where
  carrier := {f | ∃ C, Controlled r f C}
  zero_mem' := ⟨0,Controlled.zero⟩
  add_mem' := by
    rintro f g ⟨C,hC⟩ ⟨D,hD⟩
    exact ⟨_,hC.add hD⟩
  smul_mem' := by
    rintro c f ⟨C,hC⟩
    exact ⟨_,hC.smul c⟩

def Space (A : Type) (r : ℝ) := ↥(domain A r)

def Controlled.lift {f : (Site → A) → ℂ} (h : Controlled r f C) : Space A r :=
  ⟨f,C,h⟩

namespace Space

instance : AddCommGroup (Space A r) := inferInstanceAs (AddCommGroup ↥(domain A r))

instance : Module ℂ (Space A r) := inferInstanceAs (Module ℂ ↥(domain A r))

def values (z : Space A r) : (Site → A) → ℂ := (show ↥(domain A r) from z).val

theorem values_ext {z v : Space A r} (h : ∀ a, z.values a = v.values a) : z = v :=
  Subtype.ext (funext h)

def cost (z : Space A r) := sInf {C | Controlled r z.values C}

theorem valid (z : Space A r) : {C | Controlled r z.values C}.Nonempty :=
  (show ↥(domain A r) from z).property

theorem achieved (z : Space A r) : Controlled r z.values z.cost := by
  apply Controlled.approach
  intro ε hε
  obtain ⟨C,hC,h⟩ := exists_lt_of_csInf_lt z.valid (lt_add_of_pos_right z.cost hε)
  exact Controlled.mono hC h.le

variable [Fact (1 < r)]

theorem lower (r : ℝ) [Fact (1 < r)] : 1 ≤ r := (Fact.out : 1 < r).le

theorem cost_le (z : Space A r) (h : Controlled r z.values C) : z.cost ≤ C := by
  have hb : BddBelow {C | Controlled r z.values C} :=
    ⟨0,fun _ hh => Controlled.nonneg hh (zero_le_one.trans (lower r))⟩
  exact csInf_le hb h

theorem zero_cost : (0 : Space A r).cost = 0 :=
  le_antisymm (cost_le _ Controlled.zero) ((achieved _).nonneg (zero_le_one.trans (lower r)))

theorem neg_cost (z : Space A r) : (-z).cost = z.cost := by
  have he (v : Space A r) : (-v).cost ≤ v.cost := cost_le _ v.achieved.neg
  exact le_antisymm (he z) (by simpa only [neg_neg] using he (-z))

theorem zero_of_cost (z : Space A r) (h : z.cost = 0) : z = 0 := by
  apply values_ext
  intro a
  exact norm_le_zero_iff.mp ((z.achieved.norm_le (lower r) a).trans_eq h)

instance : NormedAddCommGroup (Space A r) :=
  fast_instance% AddGroupNorm.toNormedAddCommGroup
    { toFun := cost
      map_zero' := zero_cost
      neg' := neg_cost
      add_le' := fun z v => cost_le _ (z.achieved.add v.achieved)
      eq_zero_of_map_eq_zero' := zero_of_cost }

instance : NormedSpace ℂ (Space A r) where
  norm_smul_le c z := cost_le _ (z.achieved.smul c)

def read (r : ℝ) [Fact (1 < r)] (a : Site → A) : Space A r →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun z : Space A r => z.values a
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Space A r →ₗ[ℂ] ℂ)
    1 (fun z => by rw [one_mul]; exact z.achieved.norm_le (lower r) a)

@[ext] theorem ext {z v : Space A r} (h : ∀ a, read r a z = read r a v) : z = v :=
  values_ext h

theorem read_le (a : Site → A) (z : Space A r) : ‖read r a z‖ ≤ ‖z‖ :=
  z.achieved.norm_le (lower r) a

theorem norm_read_le (r : ℝ) [Fact (1 < r)] (a : Site → A) : ‖read r a‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by rw [one_mul]; exact read_le a z)

theorem controlled (z : Space A r) (C : ℝ) :
    Controlled r (fun a => read r a z) C ↔ ‖z‖ ≤ C :=
  ⟨fun h => z.cost_le h,fun h => z.achieved.mono h⟩

theorem self (z : Space A r) : Controlled r (fun a => read r a z) ‖z‖ :=
  (z.controlled _).mpr le_rfl

end Space

variable [Fact (1 < r)] {f : (Site → A) → ℂ}

@[simp] theorem Controlled.read_lift (h : Controlled r f C) (a : Site → A) :
    Space.read r a h.lift = f a := rfl

theorem Controlled.norm_lift (h : Controlled r f C) : ‖h.lift‖ ≤ C :=
  (h.lift.controlled C).mp h

end UniqueCFT.Report.Polymer
end
