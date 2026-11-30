module

public import NonzeroQFT.MagnetizationDecay
public import NonzeroQFT.SelectionMMS

/-! The critical bubble divergence forces superlinear susceptibility along a sequence. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- The MMS radial estimate and the critical bubble divergence imply the growth input
for the susceptibility record selector. The bubble input is the three-dimensional
critical case of
[Duminil-Copin–Panis, Theorem 1.8](https://arxiv.org/html/2404.05700v2#S1.ThmThm8). -/
theorem selectionGrowth_of_boxAverage_bubble {ν : CriticalState} (m : HasBoxAverageBound ν)
    (hG : ∀ x, 0 ≤ spinCorrelation ν x)
    (hbubble : ¬ Summable (fun x : Site => spinCorrelation ν x ^ 2)) :
    ∀ C : ℝ, ∃ n : ℕ, 0 < n ∧ C < boxSusceptibility ν n / (n : ℝ) := by
  classical
  obtain ⟨K, hK, hbound⟩ := m
  intro C
  by_contra! hC
  let weight : Site → ℝ :=
    Function.update (fun x : Site => (K * C) ^ 2 * ‖latticePoint 1 x‖⁻¹ ^ 4) 0 1
  have hweight : Summable weight :=
    ((summable_latticePoint_inv_pow (a := 1) one_pos).mul_left ((K * C) ^ 2)).update 0 1
  apply hbubble
  refine Summable.of_nonneg_of_le (fun x => sq_nonneg (spinCorrelation ν x)) ?_ hweight
  intro x
  by_cases hx : x = 0
  · subst x
    simp [weight]
  have hr : 0 < latticeRadius x :=
    Nat.pos_of_ne_zero fun h => hx (latticeRadius_eq_zero.mp h)
  let r : ℝ := (latticeRadius x : ℝ)
  have hr_real : 0 < r := Nat.cast_pos.mpr hr
  have hχ : boxSusceptibility ν (latticeRadius x) ≤ C * r :=
    (div_le_iff₀ hr_real).mp (hC _ hr)
  have hpoint : spinCorrelation ν x ≤ (K * C) * r⁻¹ ^ 2 := by
    calc
      _ ≤ K * boxSusceptibility ν (latticeRadius x) / r ^ 3 := hbound x hr
      _ ≤ K * (C * r) / r ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hχ hK.le)
          (pow_nonneg hr_real.le _)
      _ = _ := by
        have hr_ne : r ≠ 0 := hr_real.ne'
        field_simp
  have hsq := pow_le_pow_left₀ (hG x) hpoint 2
  rw [mul_pow, ← pow_mul] at hsq
  simpa only [weight, Function.update_of_ne hx, ← latticeRadius_cast, r] using hsq

/-- Growth from the exact published MMS comparison. -/
theorem selectionGrowth_of_MMS_bubble {ν : CriticalState} (m : SelectionMMS ν)
    (hG : ∀ x, 0 ≤ spinCorrelation ν x)
    (hbubble : ¬ Summable (fun x : Site => spinCorrelation ν x ^ 2)) :
    ∀ C : ℝ, ∃ n : ℕ, 0 < n ∧ C < boxSusceptibility ν n / (n : ℝ) :=
  selectionGrowth_of_boxAverage_bubble (m.boxAverage hG) hG hbubble

end ConstructiveQFT.Model.Ising3D.ScalingLimit
