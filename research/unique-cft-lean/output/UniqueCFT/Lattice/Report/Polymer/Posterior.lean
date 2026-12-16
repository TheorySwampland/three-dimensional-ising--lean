module

public import UniqueCFT.Lattice.Report.Polymer.Patch
public import UniqueCFT.Lattice.Report.Polymer.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Complex finite-volume expectations. The tower identity requires
only nonzero subpartitions and remains valid for arbitrary holes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

variable {H : Site → Type} [∀ i, Fintype (H i)] {a b : Site → A} {u v : HiddenState H}

abbrev Density (A : Type) (H : Site → Type) := (Site → A) → HiddenState H → ℂ

def Local (I : Finset Site) (f : Table A (HiddenState H) Y) :=
  ∀ a x y, (∀ i ∈ I, x i = y i) → f a x = f a y

omit [∀ i, Fintype (H i)] in
theorem Local.mono {f : Table A (HiddenState H) Y} (h : Local I f) (hs : I ⊆ J) :
    Local J f := fun a x y he => h a x y fun i hi => he i (hs hi)

namespace Density

variable (w : Density A H)

def mass (I : Finset Site) (a : Site → A) (x : HiddenState H) := total I (w a) x

def field (I : Finset Site) (i : Site) : Table A (HiddenState H) (H i) :=
  fun a x y => mass w (I.erase i) a (Function.update x i y) / mass w I a x

def expect (I : Finset Site) (f : Table A (HiddenState H) Y) : Table A (HiddenState H) Y :=
  fun a x y => total I (fun z => w a z * f a z y) x / mass w I a x

def Live (I : Finset Site) := ∀ a x, mass w I a x ≠ 0

theorem field_normal (hi : i ∈ I) (h : Live w I) (a : Site → A) (x : HiddenState H) :
    ∑ y, field w I i a x y = 1 := by
  unfold field mass
  rw [← Finset.sum_div,← total_erase hi]
  exact div_self (h a x)

theorem expect_out (f : Table A (HiddenState H) Y) (hf : Local S f) (hs : Disjoint S I)
    (h : Live w I) : expect w I f = f := by
  funext a x y
  rw [expect,total_factor (w a) (fun z => f a z y)]
  · exact mul_div_cancel_left₀ _ (h a x)
  intro u v hu
  exact congrFun (hf a u v (fun j hj => hu j (Finset.disjoint_left.mp hs hj))) y

theorem tower (f : Table A (HiddenState H) Y)
    (hi : i ∈ I) (h : Live w (I.erase i)) :
    expect w I f = mean (field w I i) (fun x y => Function.update x i y)
      (expect w (I.erase i) f) := by
  funext a x y
  rw [expect,total_erase hi,Finset.sum_div,mean]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [field,expect]
  have hp := h a (Function.update x i z)
  rw [mul_comm,div_mul_div_cancel₀ hp]

def point (i : Site) : Table A (HiddenState H) (H i) :=
  fun _ x y => if x i = y then 1 else 0

theorem expect_point (hi : i ∈ I) : expect w I (point i) = field w I i := by
  funext a x y
  rw [expect,total_erase hi,field]
  apply congrArg (· / _)
  rw [Finset.sum_eq_single y]
  · refine Finset.sum_congr rfl fun z _ => ?_
    simp [point,fill_out _ _ (Finset.notMem_erase i I)]
  · intro z _ hz
    simp [total,point,fill_out _ _ (Finset.notMem_erase i I),hz]
  · simp

theorem expect_sub (f g : Table A (HiddenState H) Y) :
    expect w I (f-g) = expect w I f - expect w I g := by
  funext a x y
  simp only [expect,Pi.sub_apply,total,mul_sub,Finset.sum_sub_distrib,sub_div]

theorem expect_add (f g : Table A (HiddenState H) Y) :
    expect w I (f+g) = expect w I f + expect w I g := by
  funext a x y
  simp only [expect,Pi.add_apply,total,mul_add,Finset.sum_add_distrib,add_div]

theorem expect_sum {ι : Type} (s : Finset ι) (f : ι → Table A (HiddenState H) Y) :
    expect w I (∑ j ∈ s, f j) = ∑ j ∈ s, expect w I (f j) := by
  funext a x y
  simp only [expect,Finset.sum_apply,Finset.mul_sum,total_sum,Finset.sum_div]

end Density

end UniqueCFT.Report.Polymer
end
