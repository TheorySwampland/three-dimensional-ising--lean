module

public import UniqueCFT.Analysis.ObservationError
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Choosing the observation scales. Using the mesh subsequence
`N = (2^k)^d` makes `M = N^(1/d)` exactly dyadic. This avoids rounding
the screening thickness, even when it must be integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter
open scoped Topology

/-- The geometric conditions on the observation box, the screening
thickness, the exterior cutoff, and the step of the centered difference. -/
structure ObservationRegime (N M L h : ℕ → ℝ) : Prop where
  dyadicN : ∀ k, ∃ a : ℕ, N k = (2 : ℝ)^a
  dyadicM : ∀ k, ∃ b : ℕ, M k = (2 : ℝ)^b
  dyadicL : ∀ k, ∃ c : ℕ, L k = (2 : ℝ)^c
  largeN : Tendsto N atTop atTop
  largeM : Tendsto M atTop atTop
  largeL : Tendsto L atTop atTop
  step_pos : ∀ k, 0 < h k
  smallStep : Tendsto h atTop (𝓝 0)
  smallThickness : Tendsto (fun k => M k / N k) atTop (𝓝 0)
  smallDeformation : Tendsto (fun k => N k * L k * h k) atTop (𝓝 0)
  smallLocal : Tendsto (fun k => M k ^ 2 * L k * h k / N k) atTop (𝓝 0)

/-- Exponents for `M = 2^k`, `N = M^d`, `L = N^A`, `h = N^(-B)`.
The regularity loss and screening order are fixed before taking the limit. -/
structure Observation.Exponents where
  d : ℕ
  A : ℕ
  B : ℕ
  δ : ℝ
  j : ℕ

namespace Observation.Exponents

/-- Sufficient strict margins to absorb the regularity losses and logarithms. -/
structure Valid (s : Observation.Exponents) (q η : ℝ) : Prop where
  hd : 1 < (s.d : ℝ)
  hA : 0 < (s.A : ℝ)
  hB : (s.B : ℝ) = 2 * s.A + 10
  hη : 10 < s.d * η
  hq : 5 < s.A * (q - 1)
  hδ : 0 < s.δ
  hδ' : s.δ < 1/2
  loss : (s.d : ℝ) * (1 + 2 * s.B) * s.δ < 1
  hj : (s.d : ℝ) * (3 + s.B) < s.j

/-- The loss can be chosen below any fixed positive threshold and then
the screening order above any prescribed natural number. -/
theorem exists_valid {q η δ₀ : ℝ} (hq : 1 < q) (hη : 0 < η)
    (hδ₀ : 0 < δ₀) (j₀ : ℕ) :
    ∃ s : Observation.Exponents, s.Valid q η ∧ s.δ < δ₀ ∧ j₀ < s.j := by
  obtain ⟨d, hd⟩ := exists_nat_gt (max 1 (10/η))
  obtain ⟨A, hA⟩ := exists_nat_gt (max 0 (5/(q - 1)))
  obtain ⟨hd₁, hd₂⟩ := max_lt_iff.mp hd
  obtain ⟨hA₁, hA₂⟩ := max_lt_iff.mp hA
  let B := 2 * A + 10
  let D : ℝ := d * (1 + 2 * (B : ℝ))
  have hD : 0 < D := by
    have := zero_lt_one.trans hd₁
    unfold D
    positivity
  obtain ⟨δ, hδ, hδ'⟩ := exists_between
    (show 0 < min δ₀ (min (1/2 : ℝ) (1/D)) from by positivity)
  obtain ⟨j, hj⟩ := exists_nat_gt (max (j₀ : ℝ) (d * (3 + (B : ℝ))))
  obtain ⟨hj₁, hj₂⟩ := max_lt_iff.mp hj
  obtain ⟨hδ₁, hδ₂⟩ := lt_min_iff.mp hδ'
  obtain ⟨hδ₃, hδ₄⟩ := lt_min_iff.mp hδ₂
  refine ⟨⟨d, A, B, δ, j⟩, ?_, hδ₁, by exact_mod_cast hj₁⟩
  refine ⟨hd₁, hA₁, ?_, (div_lt_iff₀ hη).mp hd₂, (div_lt_iff₀ (sub_pos.mpr hq)).mp hA₂,
    hδ, hδ₃, ?_, hj₂⟩
  · change (B : ℝ) = _
    simp [B]
  · exact (mul_comm D δ).trans_lt ((lt_div_iff₀ hD).mp hδ₄)

def M (k : ℕ) : ℝ := (2 : ℝ)^k

def N (s : Observation.Exponents) (k : ℕ) : ℝ := M k ^ s.d

def L (s : Observation.Exponents) (k : ℕ) : ℝ := s.N k ^ s.A

def h (s : Observation.Exponents) (k : ℕ) : ℝ := (s.N k ^ s.B)⁻¹

theorem M_pos (k : ℕ) : 0 < M k := by unfold M; positivity

theorem M_large : Tendsto M atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

theorem M_rpow_zero {r : ℝ} (hr : r < 0) :
    Tendsto (fun k => M k ^ r) atTop (𝓝 0) := by
  simpa only [neg_neg, Function.comp_def] using
    (tendsto_rpow_neg_atTop (neg_pos.mpr hr)).comp M_large

variable (s : Observation.Exponents)

theorem N_eq (k : ℕ) : s.N k = M k ^ (s.d : ℝ) :=
  (Real.rpow_natCast _ _).symm

theorem L_eq (k : ℕ) : s.L k = M k ^ ((s.d : ℝ) * s.A) := by
  rw [L, N, Real.rpow_natCast_mul (M_pos k).le, Real.rpow_natCast]

theorem h_eq (k : ℕ) : s.h k = M k ^ (-((s.d : ℝ) * s.B)) := by
  rw [h, N, Real.rpow_neg (M_pos k).le, Real.rpow_natCast_mul (M_pos k).le,
    Real.rpow_natCast]

variable {s : Observation.Exponents} {q η : ℝ}

theorem Valid.thickness (hs : s.Valid q η) (k : ℕ) :
    s.N k ^ (s.d : ℝ)⁻¹ = M k := by
  have hd : 0 < (s.d : ℝ) := zero_lt_one.trans hs.hd
  rw [s.N_eq, ← Real.rpow_mul (M_pos k).le, mul_inv_cancel₀ hd.ne', Real.rpow_one]

theorem Valid.regime (hs : s.Valid q η) : ObservationRegime s.N M s.L s.h := by
  have hd := hs.hd
  have hA := hs.hA
  have hB := hs.hB
  have hd₀ : 0 < (s.d : ℝ) := zero_lt_one.trans hd
  have hB₀ : 0 < (s.B : ℝ) := by linarith
  have hdA : 0 < (s.d : ℝ) * s.A := mul_pos hd₀ hA
  have hdB := congrArg (fun x : ℝ => s.d * x) hB
  have hN : Tendsto s.N atTop atTop :=
    (tendsto_pow_atTop (show s.d ≠ 0 by exact_mod_cast hd₀.ne')).comp M_large
  refine ⟨fun k => ⟨k * s.d, (pow_mul _ _ _).symm⟩,
    fun k => ⟨k, rfl⟩, fun k => ⟨k * s.d * s.A, by simp only [L, N, M, pow_mul]⟩,
    hN, M_large,
    (tendsto_pow_atTop (show s.A ≠ 0 by exact_mod_cast hA.ne')).comp hN, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [s.h_eq k]
    exact Real.rpow_pos_of_pos (M_pos k) _
  · simp_rw [show s.h = fun k => M k ^ (-((s.d : ℝ) * s.B)) from funext s.h_eq]
    exact M_rpow_zero (neg_neg_of_pos (mul_pos hd₀ hB₀))
  · refine (M_rpow_zero (sub_neg.mpr hd)).congr' (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [Real.rpow_sub (M_pos k), Real.rpow_one, s.N_eq k]
  · refine (M_rpow_zero (show (s.d : ℝ) + s.d * (s.A : ℝ) + -(s.d * (s.B : ℝ)) < 0 by
      linarith)).congr' (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [Real.rpow_add (M_pos k), Real.rpow_add (M_pos k), s.N_eq, s.L_eq, s.h_eq]
  · refine (M_rpow_zero (show (2 : ℝ) + s.d * (s.A : ℝ) + -(s.d * (s.B : ℝ)) - s.d < 0 by
      linarith)).congr' (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [Real.rpow_sub (M_pos k), Real.rpow_add (M_pos k), Real.rpow_add (M_pos k),
      s.L_eq, s.h_eq, s.N_eq]
    norm_num

end Observation.Exponents
end UniqueCFT
end
