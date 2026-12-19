module

public import StressTensor.IsingIII.Score.Entropy.YoungBound

/-! An entropy bound controls the average of finitely many magnetic
responses. Centering removes the expectations from the mixed readings. -/

@[expose] public section
namespace StressTensor.IsingIII.Score

open MeasureTheory

/-- One small exponential moment of the centered average suffices. The
individual products only need exponential moments at some positive
parameters, which can depend on the pair. -/
theorem entropy_pairing {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] {m : ℕ} (X Y : Fin m → Ω → ℝ) (Z : Ω → ℝ)
    (hZ : Integrable Z ρ)
    (hE : Integrable (fun ω => |Z ω| * Real.log (1 + |Z ω|)) ρ)
    (h0 : (∫ ω, Z ω ∂ρ) = 0) {t : ℝ} (ht : 0 < t)
    (hi : Integrable (fun ω => Real.exp (t * |average ρ X Y ω|)) ρ)
    (he : (∫ ω, Real.exp (t * |average ρ X Y ω|) ∂ρ) ≤ 2)
    (hp : ∀ i, ∃ r : ℝ, 0 < r ∧ Integrable (fun ω => Real.exp (r * |X i ω * Y i ω|)) ρ)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) :
    t * |(m : ℝ)⁻¹ * ∑ i, ∫ ω, Z ω * (X i ω * Y i ω) ∂ρ| ≤
      (∫ ω, |Z ω| * Real.log (1 + |Z ω|) ∂ρ) + 2 := by
  have hprod (i : Fin m) : Integrable (fun ω => Z ω * (X i ω * Y i ω)) ρ := by
    obtain ⟨r, hr, hi'⟩ := hp i
    exact integrable_entropy_mul hZ hE ((hX i).mul (hY i)) hr hi'
  let A (i : Fin m) (ω : Ω) :=
    Z ω * (X i ω * Y i ω) - Z ω * (∫ w, X i w * Y i w ∂ρ)
  have hA (i : Fin m) : Integrable (A i) ρ := (hprod i).sub (hZ.mul_const _)
  have hmean (i : Fin m) :
      (∫ ω, A i ω ∂ρ) = ∫ ω, Z ω * (X i ω * Y i ω) ∂ρ := by
    unfold A
    rw [integral_sub (hprod i) (hZ.mul_const _), integral_mul_const, h0, zero_mul, sub_zero]
  have hsum : (fun ω => Z ω * average ρ X Y ω) =
      (fun ω => (m : ℝ)⁻¹ * ∑ i, A i ω) := by
    funext ω
    rw [average, mul_left_comm, Finset.mul_sum]
    simp only [A, mul_sub]
  have hint : Integrable (fun ω => Z ω * average ρ X Y ω) ρ := by
    rw [hsum]
    exact (integrable_finsetSum _ fun i _ => hA i).const_mul _
  have hb := entropy_integral_bound hE hint ht hi
  rw [hsum, integral_const_mul, integral_finsetSum _ fun i _ => hA i] at hb
  simp only [hmean] at hb
  exact hb.trans (add_le_add_right he _)

end StressTensor.IsingIII.Score
