module

public import UniqueCFT.Model.Report.Null.LevelParity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The spin and central inversion projections with the parity needed
by positive-order translation differences vanish on level 3-k. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open _root_.UniqueCFT.Radial
open scoped TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)

private theorem odd_eq_zero {H : Type} [AddCommMonoid H] [Module ℝ H]
    (T : Module.End ℝ H) (x : H) (hx : x = T x) :
    (1 + (-1:ℝ) • T : Module.End ℝ H) x = 0 := by
  rw [LinearMap.add_apply,one_apply_eq_self,LinearMap.smul_apply,← hx]
  calc
    x + (-1:ℝ) • x = (1+(-1):ℝ) • x := by rw [add_smul,one_smul]
    _ = 0 := by rw [add_neg_cancel,zero_smul]

theorem level_parity {k : ℕ} (hk : 0 < k) (hd : d = 3-(k:ℝ)) :
    ∀ x, (1 + ((-1:ℝ)^k) • levelInvert hμ hcf d : Module.End ℝ (level hcf.1 d))
      ((1 + levelSpin hμ hcf d) x) = 0 := by
  intro x
  let y := (1 + levelSpin hμ hcf d) x
  have he : Even hμ y.val := by
    change spin hμ (x.val + spin hμ x.val) = x.val + spin hμ x.val
    rw [map_add,spin_twice,add_comm]
  have hr : k = 1 ∨ k = 3 ∨ k = 2 ∨ 4 ≤ k := by omega
  rcases hr with h | h | h | h
  · subst k
    rw [pow_one]
    exact odd_eq_zero (H := ↥(level hcf.1 d)) (levelInvert hμ hcf d) y
      (sub_eq_zero.mp (odd_projection hμ hcf (by norm_num at hd; linarith) y he))
  · subst k
    rw [show (-1:ℝ)^3 = -1 by norm_num]
    exact odd_eq_zero (H := ↥(level hcf.1 d)) (levelInvert hμ hcf d) y
      (sub_eq_zero.mp (odd_projection hμ hcf (by norm_num at hd; linarith) y he))
  · subst k
    norm_num at hd
    have hz : y = 0 := Subtype.ext (((mem_level_iff hμ hcf).mp y.property).even_zero hμ
      (by linarith) (by linarith) he)
    exact (congrArg (1 + ((-1:ℝ)^2) • levelInvert hμ hcf d : Module.End ℝ (level hcf.1 d))
      hz).trans (map_zero _)
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast h
  exact negative_level hμ hcf (by linarith) _

def ScalarParity (A : Type) [CommRing A] [Algebra ℝ A]
    {H : Type} [AddCommMonoid H] [Module ℝ H] (T J : Module.End ℝ H) (k : ℕ) : Prop :=
  ∀ x, (1 + ((-1:A)^k) • J.baseChange A : Module.End A (A ⊗[ℝ] H))
    ((1 + T.baseChange A : Module.End A (A ⊗[ℝ] H)) x) = 0

private theorem scalar_parity (A : Type) [CommRing A] [Algebra ℝ A]
    {H : Type} [AddCommMonoid H] [Module ℝ H] (T J : Module.End ℝ H) (k : ℕ)
    (h : ∀ x, (1 + ((-1:ℝ)^k) • J : Module.End ℝ H) ((1+T) x) = 0) :
    ScalarParity A T J k := by
  have he : (1 + ((-1:ℝ)^k) • J : Module.End ℝ H).comp (1+T) = 0 := LinearMap.ext h
  have hh := congrArg (LinearMap.baseChange A) he
  simp only [LinearMap.baseChange_comp,LinearMap.baseChange_add,LinearMap.baseChange_one,
    LinearMap.baseChange_smul,LinearMap.baseChange_zero] at hh
  rw [← algebraMap_smul A ((-1:ℝ)^k),map_pow,map_neg,map_one] at hh
  exact LinearMap.congr_fun hh

theorem level_parity_scalar (A : Type) [CommRing A] [Algebra ℝ A] {k : ℕ}
    (hk : 0 < k) (hd : d = 3-(k:ℝ)) :
    ScalarParity A (H := ↥(level hcf.1 d)) (levelSpin hμ hcf d) (levelInvert hμ hcf d) k :=
  scalar_parity A (H := ↥(level hcf.1 d)) (levelSpin hμ hcf d) (levelInvert hμ hcf d) k
    (level_parity hμ hcf hk hd)

end UniqueCFT.Report.Null
end
