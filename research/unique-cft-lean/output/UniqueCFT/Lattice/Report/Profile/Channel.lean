module

public import UniqueCFT.Lattice.Report.Null.Power
public import UniqueCFT.Analysis.Rigidity.Ward.Sandwich
public import UniqueCFT.Analysis.Rigidity.Ward.Channel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual dilation exponents of the marked pair coefficients.
At input energies three, the only resonant output after the volume
factor is exactly energy three. Nilpotent corrections have a common
order bounded by three times the length of the finite ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open Rigidity.Profile Rigidity.Ward Null
open Real (exp log exp_pos)

variable {A : Type} [CommRing A] [Algebra ℝ A] {B : Base A}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem marker_power_zero [Module A V] [IsScalarTower ℝ A V] {C : V →ₗ[A] V}
    {T : V ≃L[ℝ] V} {t : ℝ} (ht : ∀ x, T x = C x)
    (hc : B.Small 1 (C - algebraMap ℝ A t • LinearMap.id)) :
    (T.toContinuousLinearMap - t • 1)^B.order = 0 := by
  let Y := T.toContinuousLinearMap - t • 1
  have hm (k : ℕ) (x : V) : (Y^k) x ∈ B.layer V k := by
    induction k with
    | zero => rw [Base.layer_zero]; exact Submodule.mem_top
    | succ k ih =>
      have he := hc.push ih
      rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,algebraMap_smul] at he
      rw [pow_succ',mul_apply_eq_comp]
      change T _ - t • _ ∈ _
      rw [ht]
      exact he
  ext x
  simpa only [Base.layer_order,Submodule.mem_bot,zero_apply,Y] using hm B.order x

theorem channel_ratio {b : ℕ} (hb : 2 ≤ b) (d : ℝ) :
    ((b:ℝ)⁻¹)^3 * (exp (-log b*d)*(exp (-log b*3))⁻¹*(exp (-log b*3))⁻¹) = 1 ↔ d = 3 := by
  have hb' : 1 < (b:ℝ) := by exact_mod_cast (show 1 < b from hb)
  have he : ((b:ℝ)⁻¹)^3 = exp (-log b*3) := by
    rw [show -log b*3 = -log b + -log b + -log b by ring,Real.exp_add,Real.exp_add,
      Real.exp_neg,Real.exp_log (zero_lt_one.trans hb')]
    ring
  rw [he,← Real.exp_neg,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_eq_one_iff,
    show -log b*3 + (-log b*d + -(-log b*3) + -(-log b*3)) = log b * (3-d) by ring,
    mul_eq_zero,or_iff_right (Real.log_pos hb').ne',sub_eq_zero,eq_comm]

variable {α W : Type} {Z : α → Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)] [∀ i, CompleteSpace (Z i)]
    {b m : ℕ} {a : α} {d : α → ℝ}
    {U : V ≃L[ℝ] V} {E : W ≃L[ℝ] W} {F : ∀ i, Z i ≃L[ℝ] Z i}
    {f : ∀ i, Grid (Fin 3) → V →L[ℝ] W →L[ℝ] Z i}

set_option synthInstance.maxSize 4096 in
def threeChannels
    (h : ∀ i, Scheme (V := V →L[ℝ] W →L[ℝ] Z i) b (radial (Fin 3)) (coupling U E (F i)) (f i))
    (ha : ∀ i, d i = 3 ↔ i = a)
    (hu : (U.toContinuousLinearMap - exp (-log b*3) • 1)^m = 0)
    (he : (E.toContinuousLinearMap - exp (-log b*3) • 1)^m = 0)
    (hf : ∀ i, ((F i).toContinuousLinearMap - exp (-log b*d i) • 1)^m = 0) :
    Channels (W := fun i => V →L[ℝ] W →L[ℝ] Z i) a
      (fun i => kernel (V := V →L[ℝ] W →L[ℝ] Z i) b (coupling U E (F i)) (f i)) where
  r := (b:ℝ)⁻¹
  ratio := ⟨inv_pos.mpr (base_pos (h a).base),
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < b from (h a).base))⟩
  T i := (coupling U E (F i)).symm.toContinuousLinearMap
  q i := exp (-log b*d i)*(exp (-log b*3))⁻¹*(exp (-log b*3))⁻¹
  m _ := m+m+m
  scale i _ hz := (h i).contract (norm_pos_iff.mpr hz)
  order i := coupling_sub_pow
    (inverse_power_zero (exp_pos _) hu
      (ContinuousLinearMap.ext U.apply_symm_apply) (ContinuousLinearMap.ext U.symm_apply_apply))
    (inverse_power_zero (exp_pos _) he
      (ContinuousLinearMap.ext E.apply_symm_apply) (ContinuousLinearMap.ext E.symm_apply_apply))
    (hf i)
  critical i := (channel_ratio (h i).base (d i)).trans (ha i)

end UniqueCFT.Report.Profile
end
