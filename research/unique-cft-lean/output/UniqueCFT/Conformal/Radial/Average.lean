module

public import UniqueCFT.Conformal.Radial.Along
public import UniqueCFT.Analysis.Quadrature.Limit
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Unnormalized sample sums of a low radial mode have a volume
term with an error of order one over the grid length. Both bounds
are linear in the norm of the inserted sphere variable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Rigidity.Quadrature

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem sample_sum {f : Point → F} {N : ℕ} {M : ℝ} {z : F} (hN : 0 < N)
    (h : ‖((N:ℝ)^3)⁻¹ • (∑ i : Fin 3 → Fin N, f (node i)) - z‖ ≤ 3*M/(N:ℝ)^4) :
    ‖(∑ i : Fin 3 → Fin N, f (node i)) - (N:ℝ)^3 • z‖ ≤ 3*M/(N:ℝ) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hq := mul_le_mul_of_nonneg_left h (show 0 ≤ (N:ℝ)^3 by positivity)
  refine le_trans ?_ (hq.trans_eq (by field_simp))
  conv_rhs =>
    lhs
    rw [← Real.norm_of_nonneg (show 0 ≤ (N:ℝ)^3 by positivity)]
  rw [← norm_smul,smul_sub,smul_inv_smul₀ (by positivity)]

variable [CompleteSpace F]

theorem sample_average {f : Point → F} {M : ℝ} (hf : AlongAxes f M) :
    ∃ z : F, ‖z‖ ≤ 3*M + ‖f 0‖ ∧ ∀ N : ℕ, 0 < N →
      ‖(∑ i : Fin 3 → Fin N, f (node i)) - (N:ℝ)^3 • z‖ ≤ 3*M/(N:ℝ) := by
  obtain ⟨z,hz⟩ := hf.exists_average
  have hu (N : ℕ) (hN : 0 < N) :
      ‖(∑ i : Fin 3 → Fin N, f (node i)) - (N:ℝ)^3 • z‖ ≤ 3*M/(N:ℝ) := by
    apply sample_sum (f := f) hN
    simpa only [Pi.zero_apply,add_zero] using! hz N hN 0
  refine ⟨z,?_,hu⟩
  have hh : ‖f 0 - z‖ ≤ 3*M := by
    have he (i : Fin 3 → Fin 1) : node i = 0 := by
      funext j
      simp [node]
    simpa [he] using hu 1 one_pos
  rw [norm_sub_rev] at hh
  have he := norm_sub_le_norm_sub_add_norm_sub z (f 0) 0
  simp only [sub_zero] at he
  exact he.trans (add_le_add hh le_rfl)

namespace LocalFunctional

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r d ρ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (h : LocalFunctional μ F ρ) (hcf : IsConformalField μ Δ)

theorem profile_average (hp : h.Periodic hμ) (ha : ContDiffOn ℝ 4 (S hcf.1) (Ioi 0))
    (hr : 0 < r) (hr' : 5*r ≤ ρ) (d : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Space μ, Mode hcf.1 d w →
      ∃ z : F, ‖z‖ ≤ C * ‖w‖ ∧ ∀ N : ℕ, 0 < N →
        ‖(∑ i : Fin 3 → Fin N, h.profile hμ hcf.1 d r w (node i)) -
          (N:ℝ)^3 • z‖ ≤ C * ‖w‖/(N:ℝ) := by
  obtain ⟨B,hB,hb⟩ := h.along hμ hcf hp ha hr hr' d
  obtain ⟨T,hT⟩ := h.read_linear hμ hcf.1 0 hr
  refine ⟨3*B + ‖(r^d)⁻¹‖ * ‖T‖,by positivity,fun w hw => ?_⟩
  obtain ⟨z,hz,hz'⟩ := sample_average (hb w hw)
  refine ⟨z,hz.trans ?_,fun N hN => (hz' N hN).trans ?_⟩
  · rw [add_mul,mul_assoc,mul_assoc,profile,hT,norm_smul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (T.le_opNorm w) (norm_nonneg _))
  · rw [add_mul,mul_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

structure Averages (hμ : IsSubsequentialScalingLimit ν p a μ)
    (h : LocalFunctional μ F ρ) {hs : IsScaleCovariant μ Δ} (M : LowModes hs) (r : ℝ) where
  C : ℝ → ℝ
  value : ℝ → Space μ → F
  positive : ∀ d ∈ M.levels, 0 ≤ C d
  bound : ∀ d ∈ M.levels, ∀ w, ‖value d w‖ ≤ C d * ‖w‖
  error : ∀ d ∈ M.levels, ∀ w, ∀ N : ℕ, 0 < N →
    ‖(∑ i : Fin 3 → Fin N, h.profile hμ hs d r (M.part d w) (node i)) -
      (N:ℝ)^3 • value d w‖ ≤ C d * ‖w‖/(N:ℝ)

theorem averages (hp : h.Periodic hμ) (ha : ContDiffOn ℝ 4 (S hcf.1) (Ioi 0))
    (hr : 0 < r) (hr' : 5*r ≤ ρ) (M : LowModes hcf.1) :
    Nonempty (h.Averages hμ M r) := by
  choose C hC hZ using h.profile_average hμ hcf hp ha hr hr'
  have hz (d : ℝ) (hd : d ∈ M.levels) (w : Space μ) := hZ d _ (M.mode d hd w)
  choose! Z h₁ h₂ using hz
  have hb (d : ℝ) (hd : d ∈ M.levels) (w : Space μ) : C d * ‖M.part d w‖ ≤ C d * ‖w‖ :=
    mul_le_mul_of_nonneg_left (((M.part d).le_of_opNorm_le (M.bound d hd) w).trans_eq
      (one_mul _)) (hC d)
  exact ⟨⟨C,Z,fun d _ => hC d,fun d hd w => (h₁ d hd w).trans (hb d hd w),
    fun d hd w N hN => (h₂ d hd w N hN).trans
      (div_le_div_of_nonneg_right (hb d hd w) (by positivity))⟩⟩

end LocalFunctional
end UniqueCFT.Radial
end
