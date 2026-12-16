module

public import UniqueCFT.Lattice.Report.Arc.Divergence
public import UniqueCFT.Lattice.Report.Projection.Decompose
import NonzeroQFT.AtlasUpperCubeGeometry
import IsingI.Harnack.Cut
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! A coordinate path from the translated reading back to the
original one. The intermediate displacements stay inside the box
of the initial shift, including when a coordinate is negative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Path

open QFTModel.Ising3D Projection
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical

variable {Y : Type}

def node (j : Site) (n : ℕ) : Site := fun i => if i.val < n then 0 else -j i

def start (i : Fin 3) (j : Site) :=
  if 0 ≤ j i then node j i.val else node j (i.val+1)

def visit (i : Fin 3) (j : Site) (n : ℕ) := start i j + n • axis i

def weight (i : Fin 3) (j : Site) : ℝ := if 0 ≤ j i then 1 else -1

theorem coord_bound (j : Site) (i : Fin 3) : (j i).natAbs ≤ latticeRadius j :=
  Finset.le_sup (f := fun k => (j k).natAbs) (Finset.mem_univ i)

theorem off_axis (j : Site) (i k : Fin 3) (h : k ≠ i) :
    node j i.val k = node j (i.val+1) k := by
  have hh : k.val ≠ i.val := mt Fin.ext h
  unfold node
  split <;> split <;> first | rfl | omega

theorem visit_mem (i : Fin 3) (j : Site) {n : ℕ} (hn : n ≤ (j i).natAbs) :
    visit i j n ∈ box (latticeRadius j) := by
  apply mem_box_iff_latticeRadius_le.mpr
  apply Finset.sup_le
  intro k _
  apply le_trans _ (coord_bound j k)
  by_cases hk : k = i
  · subst k
    simp only [visit,Pi.add_apply,Pi.smul_apply,axis,Pi.single_eq_same,start]
    simp only [nsmul_eq_mul,mul_one]
    split <;> simp only [node,lt_self_iff_false,↓reduceIte,lt_add_one] <;> omega
  simp only [visit,Pi.add_apply,Pi.smul_apply,axis,Pi.single_eq_of_ne hk,
    smul_zero,add_zero,start,apply_ite (fun v : Site => v k),off_axis j i k hk,ite_self]
  unfold node
  split <;> simp

theorem visit_end (i : Fin 3) (j : Site) : visit i j (j i).natAbs =
    if 0 ≤ j i then node j (i.val+1) else node j i.val := by
  funext k
  by_cases hk : k = i
  · subst k
    simp only [visit,Pi.add_apply,Pi.smul_apply,axis,Pi.single_eq_same,start]
    simp only [nsmul_eq_mul,mul_one]
    split <;> simp only [node,lt_self_iff_false,↓reduceIte,lt_add_one] <;> omega
  simp only [visit,Pi.add_apply,Pi.smul_apply,axis,Pi.single_eq_of_ne hk,
    smul_zero,add_zero,start,apply_ite (fun v : Site => v k),off_axis j i k hk,ite_self]

theorem visit_succ (i : Fin 3) (j : Site) (n : ℕ) :
    visit i j (n+1) = axis i + visit i j n := by
  rw [visit,visit,add_smul,one_smul]
  abel

def component (i : Fin 3) (j : Site) (f : (Site → Y) → ℝ) (x : Site → Y) : ℝ :=
  weight i j * ∑ n ∈ Finset.range (j i).natAbs, f (shift (visit i j n) x)

theorem component_gap (i : Fin 3) (j : Site) (f : (Site → Y) → ℝ) (x : Site → Y) :
    component i j f (shift (axis i) x) - component i j f x =
      f (shift (node j (i.val+1)) x) - f (shift (node j i.val) x) := by
  let F := fun n => f (shift (visit i j n) x)
  have hh (n : ℕ) : f (shift (visit i j n) (shift (axis i) x)) = F (n+1) := by
    unfold F
    rw [visit_succ]
    exact congrArg f (funext fun k => congrArg x (add_assoc _ _ _).symm)
  rw [component,component,← mul_sub,← Finset.sum_sub_distrib]
  simp_rw [hh]
  rw [show (fun n => F (n+1) - f (shift (visit i j n) x)) = (fun n => F (n+1)-F n) from rfl]
  rw [Finset.sum_range_sub]
  unfold F
  rw [visit_end,show visit i j 0 = start i j by simp [visit]]
  unfold start weight
  split <;> simp

theorem complete (j : Site) (f : (Site → Y) → ℝ) (x : Site → Y) :
    (∑ i : Fin 3, (component i j f (shift (axis i) x) - component i j f x)) =
      f x - f (shift (-j) x) := by
  have h₀ : node j 0 = -j := by funext i; simp [node]
  have h₃ : node j 3 = 0 := by funext i; simp [node,i.isLt]
  have hx : shift 0 x = x := funext fun k => by simp [shift]
  simp only [component_gap,Fin.sum_univ_three,Fin.val_zero,Fin.val_one,
    show (2 : Fin 3).val = 2 from rfl,zero_add,one_add_one_eq_two,
    show (2+1:ℕ) = 3 from rfl,h₀,h₃,hx]
  abel

end UniqueCFT.Report.Arc.Path
end
