module

public import StressTensor.IsingIII.RadialSpin.Odd.Maximum.Weight
public import StressTensor.IsingIII.RadialSpin.Odd.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! An extremal Casimir vector detects its positive angular frequency
by pairing with its own orbit in the ambient radial space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial StressTensor.Separation StressTensor.Unitarity
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

/-- Only the two initial derivatives are needed. The orbit may be
computed in the ambient space without restricting the group action. -/
private theorem orbit_cos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : ℝ → E →ₗᵢ[ℝ] E) (hz : ∀ v, U 0 v = v)
    (ha : ∀ s t v, U (s+t) v = U s (U t v))
    {m : ℝ} (hm : 0 < m) {u w : E} (hu : ‖u‖ = 1) (ho : ⟪u,w⟫ = 0)
    (h₁ : HasDerivAt (fun t => U t u) w 0)
    (h₂ : HasDerivAt (fun t => U t w) (-(m^2) • u) 0) (t : ℝ) :
    ⟪u, U t u⟫ = Real.cos (m*t) := by
  let F := fun s : ℝ => (m * Real.cos (m*s)) • U s u - Real.sin (m*s) • U s w
  have hd (a : ℝ) : HasDerivAt F 0 a := by
    have h := (hasDerivAt_id' a).const_mul m
    have he := ((h.cos.const_mul m).fun_smul (velocity_of_add U ha h₁ a)).fun_sub
      (h.sin.fun_smul (velocity_of_add U ha h₂ a))
    rw [map_smul] at he
    convert he using 1
    module
  have hh := is_const_of_deriv_eq_zero (fun a => (hd a).differentiableAt)
    (fun a => (hd a).deriv) (-t) 0
  have he := congrArg (U t) hh
  simp only [F, mul_zero, Real.cos_zero, Real.sin_zero, hz, mul_one, zero_smul, sub_zero,
    map_sub, map_smul, ← ha, add_neg_cancel] at he
  have hi := congrArg (fun z => ⟪u,z⟫) he
  simp only [inner_sub_right, real_inner_smul_right, ho, real_inner_self_eq_norm_sq,
    hu, one_pow, mul_zero, mul_one, sub_zero, mul_neg, Real.cos_neg] at hi
  exact mul_left_cancel₀ hm.ne' hi.symm

private theorem extract_cos {n : ℕ} (hn : 1 ≤ n) :
    extract n (fun t => (Real.cos (n*t) : ℂ)) ≠ 0 := by
  have h : (fun t => (Real.cos (n*t) : ℂ)) =
      (1 / 2 : ℂ) • (wave n + wave (-(n : ℤ))) := by
    funext t
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, wave, Int.cast_neg, Int.cast_natCast,
      Complex.exp_mul_I, Complex.ofReal_cos,
      Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [neg_mul, Complex.cos_neg, Complex.sin_neg]
    ring
  have hn' : -(n : ℤ) ≠ n := by omega
  rw [h, map_smul, map_add, extract_wave, extract_wave, ite_eq_left rfl, ite_eq_right hn']
  norm_num

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

/-- An even spin n Casimir level below energy n + 1 vanishes. The
generator is specified only by its derivative at the identity. -/
theorem casimir_exclusion {V : Submodule ℝ (Space μ)} [FiniteDimensional ℝ V]
    (A : Angular V)
    (hX : ∀ v : V, HasDerivAt (fun t => turn hμ 0 1 (t/2) v.val) (A.X v).val 0)
    {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : d < (n : ℝ) + 1)
    (he : ∀ v : V, UniqueCFT.Radial.Even hμ v.val) (hm : ∀ v : V, Mode hcf.1 d v.val)
    (hc : ∀ v : V, A.C v = ((n : ℝ) * (n + 1)) • v) (v : V) : v = 0 := by
  by_contra hv
  have : Nontrivial V := nontrivial_of_ne v 0 hv
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨u, hu, hxx⟩ := exists_casimir_weight A hp hc
  have ho : ⟪u.val, (A.X u).val⟫ = 0 := by
    change ⟪u, A.X u⟫ = 0
    have h := A.skewX u u
    rw [real_inner_comm u (A.X u)] at h
    linarith only [h]
  have h₂ := hX (A.X u)
  rw [hxx, Submodule.coe_smul] at h₂
  have h := orbit_cos (fun t => turn hμ 0 1 (t/2))
    (by intro w; rw [zero_div, turn_zero])
    (by intro s t w; rw [add_div, turn_add hμ (by decide : (0 : Fin 3) ≠ 1)])
    hp hu ho (hX u) h₂
  change ∀ t : ℝ, ⟪u.val, turn hμ 0 1 (t/2) u.val⟫ = Real.cos (n*t) at h
  have hf := even_band hμ hcf hn hd (he u) (hm u) (innerSL ℝ u.val)
  have hj : (n : ℝ) ≤ |((n : ℤ) : ℝ)| := by rw [Int.cast_natCast, abs_of_pos hp]
  have hz := hf.extract_zero hj
  simp_rw [innerSL_apply_apply, h] at hz
  exact extract_cos hn hz

end StressTensor.IsingIII.RadialSpin.Odd
end
