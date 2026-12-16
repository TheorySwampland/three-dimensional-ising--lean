module

public import UniqueCFT.Analysis.Modular.Limit.Balance
public import UniqueCFT.Analysis.Modular.Algebra
public import UniqueCFT.Entropy.Phase.Action
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix corners as eigenvectors of the real projection average

This calculation takes place in the original representation, without
a cyclicity assumption on the finite-dimensional algebra. Zero column
weights give zero vectors. Zero row weights lie outside every window.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Spectrum

open UniqueCFT.Modular
open scoped InnerProductSpace Real

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} [Fintype ι] {R : Spectrum M ι} {Ω : H}
    {i j : ι} {A : H →L[ℂ] H}

def fraction (R : Spectrum M ι) (Ω : H) (i j : ι) :=
  R.weights Ω j / (R.weights Ω i + R.weights Ω j)

theorem Diagonal.compression_block (h : R.Diagonal Ω) (hA : A ∈ M)
    (hl : (R.ray i).p * A = A) (hr : A * (R.ray j).p = A) :
    compression (localSpace M Ω) (A Ω) = R.fraction Ω i j • A Ω := by
  rcases ((R.ray j).weight_nonneg Ω).eq_or_lt with hzero | hp
  · have he : A Ω = 0 := by
      rw [← hr, mul_apply_eq_comp, ((R.ray j).weight_zero_iff Ω).mp hzero.symm, map_zero]
    rw [he, map_zero, smul_zero]
  have hk : 0 < R.weights Ω i + R.weights Ω j :=
    add_pos_of_nonneg_of_pos ((R.ray i).weight_nonneg Ω) hp
  obtain ⟨h₁,h₂⟩ := split_vacuum hA Ω
  apply compression_balance h₁ h₂ hk
  intro z hz
  have ht : Continuous (fun x : H => (R.weights Ω j : ℂ) * ⟪star A Ω,x⟫_ℂ) :=
    continuous_const.mul (continuous_const.inner continuous_id)
  have hs : Continuous (fun x : H => (R.weights Ω i : ℂ) * ⟪x,A Ω⟫_ℂ) :=
    continuous_const.mul (continuous_id.inner continuous_const)
  refine closure_minimal ?_ (isClosed_eq ht hs) hz
  rintro _ ⟨B,hB,hb,rfl⟩
  change (R.weights Ω j : ℂ) * ⟪star A Ω,B Ω⟫_ℂ = (R.weights Ω i : ℂ) * ⟪B Ω,A Ω⟫_ℂ
  rw [← expect_star_mul, star_star, ← expect_star_mul Ω B, hb.star_eq]
  exact h.balance hA hB hl hr

private theorem phase_fraction (s : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    frequencyPhase (-s) (b/(a+b)) = wave s a * wave (-s) b := by
  have hp := add_pos ha hb
  rw [frequencyPhase, show 1-b/(a+b) = a/(a+b) by field_simp; ring,
    Real.log_div hb.ne' hp.ne', Real.log_div ha.ne' hp.ne', wave, wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem Diagonal.window_block (h : R.Diagonal Ω) (hA : A ∈ M)
    (hl : (R.ray i).p * A = A) (hr : A * (R.ray j).p = A) (n : ℕ) (s : ℝ) :
    clipped (localSpace M Ω) n (-s) (window (localSpace M Ω) n (A Ω)) =
      middle n (R.fraction Ω i j) • (R.action Ω s A Ω) := by
  have he := h.compression_block hA hl hr
  rw [clipped_window he, window_eigen he, action_block _ _ _ _ _ hl hr, smul_apply, smul_comm]
  by_cases hm : middle n (R.fraction Ω i j) = 0
  · rw [hm, zero_smul, zero_smul]
  obtain ⟨hu,hv⟩ := middle_support hm
  have h₁ : 0 < R.fraction Ω i j := (threshold_pos n).trans hu
  have h₂ : R.fraction Ω i j < 1 := by linarith only [hv, threshold_pos n]
  have hp : 0 < R.weights Ω j := by
    rcases ((R.ray j).weight_nonneg Ω).eq_or_lt with hz | hz
    · have hj : R.weights Ω j = 0 := hz.symm
      simp [fraction, hj] at h₁
    · exact hz
  have hq : 0 < R.weights Ω i := by
    rcases ((R.ray i).weight_nonneg Ω).eq_or_lt with hz | hz
    · have hi : R.weights Ω i = 0 := hz.symm
      simp [fraction, hi, div_self hp.ne'] at h₂
    · exact hz
  rw [fraction, phase_fraction s hq hp]

end UniqueCFT.Entropy.PulseWord.Algebra.Spectrum
end
