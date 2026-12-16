module

public import UniqueCFT.Analysis.Quadrature.Cell
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sum over a shifted lattice is periodic, and near any shift
it is a finite sum of uniformly controlled cardinality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Quadrature

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]
    {f : Point → E} {H : ℕ} {A : ℝ} {x : Point}

def offset (H : ℕ) (z : Index) := (H:ℝ)⁻¹ • castIndex z

def pack (H : ℕ) (f : Point → E) (x : Point) := ∑' z : Index, f (offset H z + x)

def width (H : ℕ) (A : ℝ) := ⌈(H:ℝ)*(A+2)⌉₊

def active (H : ℕ) (A : ℝ) :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(width H A : ℤ)) (width H A : ℤ)

theorem active_card (hH : 0 < H) (hA : 1 ≤ A) :
    ((active H A).card:ℝ) ≤ (9*H*A:ℝ)^3 := by
  have hh : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hp := zero_lt_one.trans_le hA
  have ht : ((width H A:ℕ):ℝ) < (H:ℝ)*(A+2)+1 := Nat.ceil_lt_add_one (by positivity)
  have hc : (Finset.Icc (-(width H A:ℤ)) (width H A:ℤ)).card = 2 * width H A + 1 := by
    rw [Int.card_Icc]
    omega
  rw [active,Fintype.card_piFinset_const,hc,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one]
  apply pow_le_pow_left₀ (by positivity)
  linarith only [ht,hh,le_mul_of_one_le_right (by positivity : 0 ≤ (H:ℝ)) hA]

theorem outside_active (hH : 0 < H) (hs : ∀ x, A < ‖x‖ → f x = 0)
    (hx : ‖x‖ ≤ 2) {z : Index} (hz : z ∉ active H A) : f (offset H z+x) = 0 := by
  apply hs
  by_contra! hn
  apply hz
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH
  have hr := (norm_sub_le (offset H z+x) x).trans (add_le_add hn hx)
  rw [add_sub_cancel_right,offset,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp] at hr
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := (norm_le_pi_norm (castIndex z) i).trans (hr.trans
    (show (H:ℝ)*(A+2) ≤ width H A from Nat.le_ceil _))
  rw [castIndex_apply,Real.norm_eq_abs,abs_le] at hi
  exact Finset.mem_Icc.mpr (by exact_mod_cast hi)

theorem pack_sum (hH : 0 < H) (hs : ∀ x, A < ‖x‖ → f x = 0) (hx : ‖x‖ ≤ 2) :
    pack H f x = ∑ z ∈ active H A, f (offset H z+x) :=
  tsum_eq_sum fun _ hz => outside_active hH hs hx hz

theorem pack_shift (H : ℕ) (f : Point → E) (x : Point) (v : Index) :
    pack H f (offset H v + x) = pack H f x := by
  rw [pack,pack,← (Equiv.addRight v).tsum_eq (fun z => f (offset H z+x))]
  refine tsum_congr fun z => ?_
  rw [Equiv.coe_addRight,offset,offset,offset,map_add,smul_add,add_assoc]

theorem scaled_cell (hH : 0 < H) {y : Point} (hy : y ∈ cell) :
    ‖(H:ℝ)⁻¹ • y‖ ≤ 1 := by
  have hp : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hp)).trans (norm_cell hy)

theorem shift_small (hH : 0 < H) (x : Point) : ∃ v : Index, ‖offset H v + x‖ ≤ 1 := by
  let v := fun i => -⌊((H:ℝ) • x) i⌋
  have ht := scaled_cell hH ((shift_cell ((H:ℝ) • x) v).mpr rfl)
  rw [smul_add,inv_smul_smul₀ (by positivity : (H:ℝ) ≠ 0)] at ht
  exact ⟨v,ht⟩

end UniqueCFT.Rigidity.Quadrature
end
