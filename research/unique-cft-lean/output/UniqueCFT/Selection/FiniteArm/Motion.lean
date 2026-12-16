module

public import UniqueCFT.Selection.FiniteArm.Aperture
public import UniqueCFT.Selection.PotentialMotionRate

/-!
# From compact-aperture estimates to unit steps

The thresholds are chosen only after the physical apertures are fixed.
The same thresholds give both moving control and a stationary derivative
bound retaining the full nonnegative dissipation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set Real

/-- A lower derivative estimate uniform on each compact aperture
interval. W includes the two retained nonnegative readings. -/
structure MovingLower (P : AngularProfile) (W : ℝ → ℝ → ℝ) (c C ν : ℝ) : Prop where
  gain : 0 < c
  amplitude : 0 ≤ C
  exponent : 0 < ν
  nonneg : ∀ ε ∈ Ioc 0 P.η, ∀ t, 0 ≤ W ε t
  bound : ∀ ε₀ : ℝ, 0 < ε₀ → ∀ᶠ t in atTop, ∀ ε ∈ Icc ε₀ P.η,
    c * W ε t - C * ε ^ ν ≤ deriv (P.read ε) t - P.v * P.penalty ε t

variable {P : AngularProfile} {W : ℝ → ℝ → ℝ} {c C ν : ℝ}

theorem MovingLower.stationary (h : MovingLower P W c C ν)
    {ε₀ : ℝ} (he : 0 < ε₀) :
    ∀ᶠ t in atTop, ∀ ε ∈ Icc ε₀ P.η, c * W ε t - C * ε ^ ν ≤ deriv (P.read ε) t := by
  filter_upwards [h.bound ε₀ he] with t ht ε hε
  have hp : 0 ≤ P.penalty ε t :=
    P.bounds.penalty_nonneg P.density.pos P.kernel ⟨he.trans_le hε.1,hε.2⟩ t
  exact (ht ε hε).trans (sub_le_self _ (mul_nonneg P.speed.le hp))

theorem scale_power (P : AngularProfile) (ν : ℝ) (i : ℕ) :
    P.scale i ^ ν = P.η ^ ν * exp (-(P.v*ν)) ^ i := by
  rw [AngularProfile.scale,AngularProfile.aperture,
    Real.mul_rpow P.bounds.scale.le (exp_pos _).le, ← Real.exp_natCast_mul,
    ← Real.exp_mul]
  congr 2
  ring

/-- One common late time for all preceding intervals and all stationary
estimates on the same set of tables. -/
theorem MovingLower.threshold (h : MovingLower P W c C ν)
    (hρ : P.ρ = powerDensity P.p) :
    ∃ T : ℕ → ℕ,
      MovingControl P T (C * P.η ^ ν) (exp (-(P.v*ν))) ∧
      ∀ k, ∀ i ≤ k, ∀ s : ℝ, (T k : ℝ) ≤ s →
        c * W (P.scale i) s - (C * P.η ^ ν) * exp (-(P.v*ν)) ^ i ≤
          deriv (P.table i) s := by
  have hf (k : ℕ) : ∃ N : ℕ, ∀ s : ℝ, N ≤ s → ∀ ε ∈ Icc (P.scale (k+1)) P.η,
      c * W ε s - C * ε ^ ν ≤ deriv (P.read ε) s - P.v * P.penalty ε s := by
    obtain ⟨u,hu⟩ := eventually_atTop.mp (h.bound (P.scale (k+1)) (P.admissible _).1)
    obtain ⟨N,hN⟩ := exists_nat_ge u
    exact ⟨N,fun s hs => hu s (hN.trans hs)⟩
  choose T hT using hf
  have hi {k i : ℕ} (h : i ≤ k) : (i : ℝ) ≤ k := by exact_mod_cast h
  refine ⟨T,MovingControl.of_penalty hρ
    (mul_nonneg h.amplitude (Real.rpow_nonneg P.bounds.scale.le _))
    (exp_pos _).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos P.speed h.exponent))) ?_,?_⟩
  · filter_upwards with k i hik s hs u hu
    have ht : P.aperture (i+u) ≤ P.scale i := P.antitone (le_add_of_nonneg_right (a := (i : ℝ)) hu.1.le)
    have hε : P.aperture (i+u) ∈ Icc (P.scale (k+1)) P.η := by
      refine ⟨P.antitone ?_,ht.trans (P.admissible i).2⟩
      rw [Nat.cast_add,Nat.cast_one]
      exact add_le_add (hi hik) hu.2.le
    have hn := h.nonneg _ ⟨P.positive _,hε.2⟩ (s+u)
    refine le_trans ?_ (hT k _ (hs.trans (le_add_of_nonneg_right hu.1.le)) _ hε)
    rw [mul_assoc C, ← scale_power]
    have hp := Real.rpow_le_rpow (P.positive _).le ht h.exponent.le
    linarith only [mul_le_mul_of_nonneg_left hp h.amplitude, mul_nonneg h.gain.le hn]
  · intro k i hik s hs
    have hε : P.scale i ∈ Icc (P.scale (k+1)) P.η :=
      ⟨P.antitone (hi (hik.trans (Nat.le_succ _))),(P.admissible i).2⟩
    have hp : 0 ≤ P.penalty (P.scale i) s :=
      P.bounds.penalty_nonneg P.density.pos P.kernel (P.admissible i) s
    rw [mul_assoc C, ← scale_power]
    exact (hT k s hs _ hε).trans (sub_le_self _ (mul_nonneg P.speed.le hp))

end UniqueCFT.Selection.FiniteArm
end
