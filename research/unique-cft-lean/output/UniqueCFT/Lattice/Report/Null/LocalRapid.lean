module

public import UniqueCFT.Lattice.Report.Null.Localized
public import UniqueCFT.Lattice.Report.Null.Rapid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Rapid decay evaluated in every local seminorm. The exponent of
the sequence index and the exponent of the spatial modulus can be
chosen independently. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D
open scoped Classical

variable {Y : Type}

def fast (Y : Type) : Submodule ℝ (ℕ → ↥(localized Y)) where
  carrier := {u | ∀ d p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (z : Probe Y),
    (1+(n:ℝ))^d * (z.weight^p * |z.read (u n).val|) ≤ C}
  zero_mem' := by
    intro d p
    exact ⟨0,le_rfl,fun _ _ => by simp⟩
  add_mem' := by
    intro u v hu hv d p
    obtain ⟨C,hC,hc⟩ := hu d p
    obtain ⟨D,hD,hd⟩ := hv d p
    refine ⟨C+D,add_nonneg hC hD,fun n z => ?_⟩
    rw [Pi.add_apply,Submodule.coe_add,map_add]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_add_le _ _)
      (pow_nonneg z.positive.le _)) (by positivity)).trans ?_
    rw [mul_add,mul_add]
    exact add_le_add (hc n z) (hd n z)
  smul_mem' := by
    intro r u hu d p
    obtain ⟨C,hC,hc⟩ := hu d p
    refine ⟨|r| * C,mul_nonneg (abs_nonneg _) hC,fun n z => ?_⟩
    rw [Pi.smul_apply,Submodule.coe_smul_of_tower,map_smul,smul_eq_mul,abs_mul,
      mul_left_comm (z.weight^p),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hc n z) (abs_nonneg _)

theorem fast_separated (f : ↥(localized Y)) (hf : (fun _ => f) ∈ fast Y) : f = 0 := by
  obtain ⟨C,_,hc⟩ := hf 1 0
  refine Subtype.ext (funext fun x => ?_)
  change f.val x = 0
  by_contra hn
  have hp := abs_pos.mpr hn
  obtain ⟨m,hm⟩ := exists_nat_gt (C/|f.val x|)
  have hu := hc m (.point x)
  rw [pow_one,pow_zero,one_mul,Probe.point_apply] at hu
  linarith only [hu,hp,(div_lt_iff₀ hp).mp hm]

theorem fast_delay (f : ↥(localized Y)) (u : ℕ → ↥(localized Y)) (hu : u ∈ fast Y) :
    delay _ f u ∈ fast Y := by
  intro d p
  obtain ⟨C,hC,hc⟩ := hu d p
  obtain ⟨B,hB,hb⟩ := f.property p
  refine ⟨max B (2^d*C),hB.trans (le_max_left _ _),fun n z => ?_⟩
  cases n with
  | zero =>
    simp only [delay,Nat.cast_zero,add_zero,one_pow,one_mul]
    exact (hb z).trans (le_max_left _ _)
  | succ n =>
    refine le_trans ?_ (le_max_right _ _)
    have hh : (1+((n+1:ℕ):ℝ))^d ≤ (2*(1+(n:ℝ)))^d :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) _
    have := z.positive
    refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc n z) (by positivity)

end UniqueCFT.Report.Null
end
