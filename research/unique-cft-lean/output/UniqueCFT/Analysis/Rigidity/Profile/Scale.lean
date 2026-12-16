module

public import UniqueCFT.Analysis.Rigidity.Profile.Local
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize a lattice table by an arbitrary continuous linear
automorphism of its value space. The floor convention makes rescaling
the argument an exact shift of the mesh index. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter Set
open scoped Topology

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b n : ℕ} {x : Point ι} {g : Data ι V} {v : V}

def normalized (C : V ≃L[ℝ] V) (f : Grid ι → V) : Data ι V :=
  fun n z => (C.symm.toContinuousLinearMap^n) (f z)

def drift (b : ℕ) (C : V ≃L[ℝ] V) (f : Grid ι → V) : Grid ι → V :=
  fun z => f (b • z) - C (f z)

theorem normalized_next (C : V ≃L[ℝ] V) (f : Grid ι → V) (n : ℕ) (z : Grid ι) :
    C (normalized C f (n+1) z) = normalized C f n z := by
  rw [normalized,pow_succ',mul_apply_eq_comp]
  exact C.apply_symm_apply _

theorem normalized_error (b : ℕ) (C : V ≃L[ℝ] V) (f : Grid ι → V)
    (n : ℕ) (z : Grid ι) :
    error b (normalized C f) n z =
      (C.symm.toContinuousLinearMap^(n+1)) (drift b C f z) := by
  rw [drift,map_sub,pow_succ,mul_apply_eq_comp,mul_apply_eq_comp]
  change _ = _ - (C.symm.toContinuousLinearMap^n) (C.symm (C (f z)))
  rw [C.symm_apply_apply]
  rw [error,normalized,pow_succ,mul_apply_eq_comp]
  rfl

theorem cell_scale (b n : ℕ) (x : Point ι) :
    cell b n ((b:ℝ) • x) = cell b (n+1) x := by
  funext i
  simp only [cell,Pi.smul_apply,smul_eq_mul,pow_succ,mul_assoc]

theorem cell_refine (hb : 2 ≤ b) (n m : ℕ) (z : Grid ι) :
    cell b (n+m) (site b n z) = (b^m) • z := by
  funext i
  simp only [cell,site,Pi.smul_apply,pow_add]
  have he : (b:ℝ)^n * b^m * ((z i:ℝ)/b^n) = (((b^m:ℕ) • z i:ℤ):ℝ) := by
    rw [mul_comm ((b:ℝ)^n),mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ (base_pos hb).ne'),
      nsmul_eq_mul]
    push_cast
    rfl
  rw [he,Int.floor_intCast]

variable [DecidableEq ι]

theorem field_eq_of_tendsto
    (h : Tendsto (fun n => g n (cell b n x)) atTop (𝓝 v)) : field b g [] x = v := by
  simpa only [field,read,row,scaled,diff,List.length_nil,pow_zero,one_pow,one_smul]
    using h.limUnder_eq

theorem normalized_mixed (C : V ≃L[ℝ] V) (f : Grid ι → V) (l : List ι)
    (n : ℕ) (z : Grid ι) :
    mixed l (normalized C f) n z = (C.symm.toContinuousLinearMap^n) (diff l f z) := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    change mixed l (normalized C f) n (z+step i) - mixed l (normalized C f) n z = _
    rw [ih,ih,diff_cons,map_sub]

def kernel (b : ℕ) (C : V ≃L[ℝ] V) (f : Grid ι → V) :=
  field b (normalized C f) []

theorem Regular.kernel_scale {C : V ≃L[ℝ] V} {f : Grid ι → V} {U : Set (Point ι)}
    (h : Regular b (normalized C f) U) (hx : x ∈ U) :
    kernel b C f ((b:ℝ) • x) = C (kernel b C f x) := by
  apply field_eq_of_tendsto
  have ht := (C.continuous.tendsto _).comp ((h.converges hx).comp (tendsto_add_atTop_nat 1))
  refine ht.congr fun n => ?_
  simp only [Function.comp_apply,read,cell_scale,normalized_next]

end UniqueCFT.Rigidity.Profile
end
