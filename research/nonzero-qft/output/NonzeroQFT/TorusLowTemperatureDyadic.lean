module

public import Code.FrontierA.IsingTorusBlockQuantitative

/-! The zero mode of the dyadic torus correlation is uniformly positive at low temperature. -/

@[expose] public section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open StatMech.FrontierA
open scoped BigOperators

private theorem torusTwoPoint_diagonal {d k : ℕ} (β : ℝ) (x : IsingDyadicTorus d k) :
    isingTorusTwoPoint β x x = 1 := by
  unfold isingTorusTwoPoint
  simp only [mul_assoc, isingTorusSpinField, StatMech.Ising.spin_sq, mul_one]
  have hZ := isingTorusShiftedPartition_zero_pos (d := d) (k := k) β
  simpa [isingTorusShiftedPartition, isingTorusSpinField] using div_self (ne_of_gt hZ)

/-- The two-point function is bounded by one since every spin product is bounded by one. -/
theorem isingTorusTwoPoint_le_one_dyadic {d k : ℕ} (β : ℝ) (x y : IsingDyadicTorus d k) :
    isingTorusTwoPoint β x y ≤ 1 := by
  unfold isingTorusTwoPoint
  apply (div_le_one (isingTorusShiftedPartition_zero_pos β)).2
  simp only [isingTorusShiftedPartition, add_zero, mul_assoc]
  apply Finset.sum_le_sum
  intro σ _
  apply mul_le_of_le_one_right (Real.exp_pos _).le
  change StatMech.Ising.spin σ x * StatMech.Ising.spin σ y ≤ 1
  calc
    _ ≤ |StatMech.Ising.spin σ x * StatMech.Ising.spin σ y| := le_abs_self _
    _ = |StatMech.Ising.spin σ x| * |StatMech.Ising.spin σ y| := abs_mul _ _
    _ ≤ (1 : ℝ) * 1 := mul_le_mul (StatMech.Ising.abs_spin_le_one σ x)
      (StatMech.Ising.abs_spin_le_one σ y) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private theorem blockAverage_singleton {T : Type*} [Fintype T] [AddCommGroup T]
    (G : T → ℝ) : finiteTorusBlockDifferenceAverage G {0} = G 0 := by
  simp [finiteTorusBlockDifferenceAverage]

/-- The zero Fourier coefficient is the unnormalized spatial sum. -/
theorem zeroFourierCoeff_re {T : Type*} [Fintype T] [AddCommGroup T]
    (G : T → ℝ) : (finiteTorusFourierCoeff G 0).re = ∑ z, G z := by
  change Complex.reCLM (∑ z : T, (G z : ℂ) * (0 : AddChar T ℂ) z) = _
  simp [map_sum]

/-- In dimension three, the normalized zero mode is at least `1 - D / β` for a
constant `D` that works for every dyadic torus and positive inverse temperature `β`. -/
theorem exists_isingTorusAverage_lower_of_singleton :
    ∃ D : ℝ, 0 < D ∧ ∀ (k : ℕ) (β : ℝ), 0 < β →
      1 - D / β ≤
        (∑ z : IsingDyadicTorus 3 k, isingTorusTwoPoint β 0 z) /
          Fintype.card (IsingDyadicTorus 3 k) := by
  classical
  obtain ⟨C, hC, hGreen⟩ :=
    exists_finiteTorusBlockDifferenceAverage_zeroModeGreen_le_power (d := 3) (by decide)
  refine ⟨C + 1, by linarith, ?_⟩
  intro k β hβ
  let M := isingDyadicSide k / 2
  have hSideTwo : 2 ≤ isingDyadicSide k := by
    rw [isingDyadicSide, pow_succ]
    have hpow : 0 < (2 : ℕ) ^ (k + 1) := by positivity
    omega
  have hM : 1 ≤ M := by
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 (by simpa only [one_mul] using hSideTwo)
  have hSide : 0 < (isingDyadicSide k : ℝ) := by exact_mod_cast isingDyadicSide_pos k
  have hRatio : (M : ℝ) / isingDyadicSide k ≤ 1 := by
    apply (div_le_one hSide).2
    exact_mod_cast Nat.div_le_self (isingDyadicSide k) 2
  have hSideLe : (isingDyadicSide k : ℝ) ≤ 4 * ((M + 1 : ℕ) : ℝ) := by
    have hSideLeNat : isingDyadicSide k ≤ 4 * (M + 1) := by
      dsimp [M]
      omega
    exact_mod_cast hSideLeNat
  have hTail : (isingDyadicSide k : ℝ) ^ 2 / (16 * ((M + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    calc
      (isingDyadicSide k : ℝ) ^ 2 ≤ (4 * ((M + 1 : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hSide.le hSideLe 2
      _ = 16 * ((M + 1 : ℕ) : ℝ) ^ 2 := by ring
  have hGreenSingleton := hGreen k ({0} : Finset (IsingDyadicTorus 3 k))
    (Finset.singleton_nonempty _) M hM le_rfl
  simp only [Nat.reduceSub, pow_one, Finset.card_singleton, Nat.cast_one, mul_one]
    at hGreenSingleton
  have hGreenBound := hGreenSingleton.trans
    (add_le_add (mul_le_of_le_one_right hC.le hRatio) hTail)
  have h := isingTorusTwoPoint_blockDifferenceAverage_le_green β hβ
    ({0} : Finset (IsingDyadicTorus 3 k)) (Finset.singleton_nonempty _)
  rw [blockAverage_singleton, torusTwoPoint_diagonal, zeroFourierCoeff_re] at h
  have h' := h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hGreenBound (one_div_nonneg.mpr hβ.le)))
  apply sub_le_iff_le_add.mpr
  convert h' using 1
  ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit
