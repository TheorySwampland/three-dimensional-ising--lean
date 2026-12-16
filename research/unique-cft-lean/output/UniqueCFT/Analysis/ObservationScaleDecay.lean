module

public import UniqueCFT.Analysis.ObservationScale

/-! Decay of every term of the observation error along the chosen scales. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Exponents

open Filter
open scoped Topology

/-- A strictly negative power absorbs a logarithm, including logarithms of
the exterior cutoff, whose exponent need not be bounded uniformly in q. -/
theorem M_rpow_log_zero {r : ℝ} (hr : r < 0) (c : ℝ) :
    Tendsto (fun k => (1 + c * Real.log (M k)) * M k ^ r) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => Real.log (M k) * M k ^ r) atTop (𝓝 0) := by
    refine ((isLittleO_log_rpow_atTop (neg_pos.mpr hr)).tendsto_div_nhds_zero.comp
      M_large).congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply, Real.rpow_neg (M_pos k).le, div_inv_eq_mul]
  simpa only [add_mul, one_mul, mul_assoc, mul_zero, add_zero] using
    (M_rpow_zero hr).add (ht.const_mul c)

private theorem collect_powers {x : ℝ} (hx : 0 < x) (d A B q η δ : ℝ) (j : ℕ) :
    observationError q η δ j (x^d) x (x^(d*A)) (x^(-(d*B))) =
      x^(d*8 + d*A*2 + d*δ + -(d*B)*(1-2*δ)) +
      x^(5 + d*2 + d*A*2 + d*δ + -(d*B)*(1-2*δ)) +
      x^(d*4 + d*A*(1-q) + -(d*B)*(-δ)) +
      (1 + (d*A) * Real.log x) * x^(d*3 + -(j : ℝ) - -(d*B)) +
      (1 + d * Real.log x) * x^(9 + d*(-η+δ) + -(d*B)*(-δ)) := by
  unfold observationError
  rw [add_mul, add_mul, Real.log_rpow hx, Real.log_rpow hx]
  have ht₃ := show (x^d)^3 * (1 + d*A * Real.log x) * x^(-(j : ℝ)) / x^(-(d*B)) =
      (1 + d*A * Real.log x) * ((x^d)^3 * x^(-(j : ℝ)) / x^(-(d*B))) by ring
  rw [ht₃]
  rw [mul_assoc (1 + d * Real.log x) (x^9),
    mul_assoc (1 + d * Real.log x) (x^9 * (x^d)^(-η+δ))]
  simp only [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hx.le,
    ← Real.rpow_add hx, ← Real.rpow_sub hx]

variable {s : Observation.Exponents} {q η : ℝ}

/-- With the box and screening scales fixed as above, the entire upper
bound vanishes while the geometric side conditions remain satisfied. -/
theorem Valid.decay (hs : s.Valid q η) :
    Tendsto (fun k => observationError q η s.δ s.j (s.N k) (M k) (s.L k) (s.h k))
      atTop (𝓝 0) := by
  have hd := hs.hd
  have hd₀ : 0 < (s.d : ℝ) := zero_lt_one.trans hd
  have hdB := congrArg (fun x : ℝ => s.d * x) hs.hB
  have hloss := hs.loss
  have hBδ : 0 ≤ (s.d : ℝ) * s.B * s.δ :=
    mul_nonneg (by positivity) hs.hδ.le
  have hδd : 0 ≤ (s.d : ℝ) * s.δ := (mul_pos hd₀ hs.hδ).le
  have hdq := mul_lt_mul_of_pos_left hs.hq hd₀
  have ht₁ := M_rpow_zero (show (s.d : ℝ)*8 + s.d*(s.A : ℝ)*2 + s.d*s.δ +
      -(s.d*(s.B : ℝ))*(1-2*s.δ) < 0 by linarith only [hd, hdB, hloss])
  have ht₂ := M_rpow_zero (show 5 + (s.d : ℝ)*2 + s.d*(s.A : ℝ)*2 + s.d*s.δ +
      -(s.d*(s.B : ℝ))*(1-2*s.δ) < 0 by linarith only [hd, hdB, hloss])
  have ht₃ := M_rpow_zero (show (s.d : ℝ)*4 + s.d*(s.A : ℝ)*(1-q) +
      -(s.d*(s.B : ℝ))*(-s.δ) < 0 by linarith only [hd, hdq, hBδ, hδd, hloss])
  have ht₄ := M_rpow_log_zero (show (s.d : ℝ)*3 + -(s.j : ℝ) - -(s.d*(s.B : ℝ)) < 0 by
      linarith only [hs.hj]) (s.d * (s.A : ℝ))
  have ht₅ := M_rpow_log_zero (show 9 + (s.d : ℝ)*(-η+s.δ) + -(s.d*(s.B : ℝ))*(-s.δ) < 0 by
      linarith only [hs.hη, hBδ, hloss]) s.d
  have ht := (((ht₁.add ht₂).add ht₃).add ht₄).add ht₅
  simp only [add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [s.N_eq, s.L_eq, s.h_eq, collect_powers (M_pos k)]

end UniqueCFT.Observation.Exponents
end
