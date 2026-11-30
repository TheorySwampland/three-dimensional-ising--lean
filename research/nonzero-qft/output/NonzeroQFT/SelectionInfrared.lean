module

public import NonzeroQFT.Magnetization
public import NonzeroQFT.SelectionInfraredProbe
public import NonzeroQFT.SelectionVariance

/-! The sliding-scale infrared bound gives a uniform decay estimate in probe units. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Sliding-scale infrared bound at the fixed critical temperature, with its inverse
temperature absorbed into the constant.
[Aizenman–Duminil-Copin, Theorem 5.6](https://arxiv.org/html/1912.07973v4#S5.Thmtheorem6). -/
def SelectionSlidingInfrared (ν : CriticalState) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ r k : ℕ, 0 < k → k ≤ r →
    boxSusceptibility ν r / (r : ℝ)^2 ≤ K * (boxSusceptibility ν k / (k : ℝ)^2)

/-- Beyond physical distance one, the normalized two-site contribution is bounded
by the product of the cell volumes divided by the physical distance. -/
theorem selectionProbe_pointwise_decay_of_boxAverage {ν : CriticalState}
    (m : HasBoxAverageBound ν) (hIR : SelectionSlidingInfrared ν) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 32 ≤ N → ∀ z : Site, N ≤ latticeRadius z →
      ((normalization ν.val selectionProbe ((N : ℝ)⁻¹))⁻¹ * ((N : ℝ)⁻¹)^3)^2 *
        spinCorrelation ν z ≤ D * ((N : ℝ)⁻¹)^6 / ((latticeRadius z : ℝ) / (N : ℝ)) := by
  obtain ⟨A, hA, havg⟩ := m
  obtain ⟨K, hK, hir⟩ := hIR
  obtain ⟨c, hc, hprobe⟩ := ν.selectionProbe_normalization_lower
  let D : ℝ := A * K * 32^2 / c
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro N hN z hz
  let n : ℝ := N
  let a := n⁻¹
  let k := N / 16
  let r : ℝ := latticeRadius z
  let Z := normalization ν.val selectionProbe a
  have hn_nat : 0 < N := by omega
  have hn : 0 < n := Nat.cast_pos.mpr hn_nat
  have ha : 0 < a := inv_pos.mpr hn
  have hk : 0 < k := by dsimp [k]; omega
  have hkr : k ≤ latticeRadius z := (Nat.div_le_self N 16).trans hz
  have hr_nat : 0 < latticeRadius z := hn_nat.trans_le hz
  have hr : 0 < r := Nat.cast_pos.mpr hr_nat
  have hZ : 0 < Z := (ν.selectionProbe_variance N hn_nat (isMagnetizationAtMesh ha)).1
  have hscale : n ≤ 32 * (k : ℝ) := by
    change (N : ℝ) ≤ 32 * (k : ℝ)
    exact_mod_cast (show N ≤ 32 * k by dsimp [k]; omega)
  have hden : (n / 32)^2 ≤ (k : ℝ)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hχ0 : 0 ≤ boxSusceptibility ν k :=
    Finset.sum_nonneg fun x _ => ν.spinCorrelation_nonneg x
  have hsmall : boxSusceptibility ν k / (k : ℝ)^2 ≤ 32^2 * (Z^2 * (n / c)) := by
    calc
      _ ≤ boxSusceptibility ν k / (n / 32)^2 :=
        div_le_div_of_nonneg_left hχ0 (by positivity) hden
      _ = 32^2 * ((c * a^3 * boxSusceptibility ν k) * (n / c)) := by
        dsimp [a]
        field_simp [hn.ne', hc.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hprobe N hN) (by positivity)) (by norm_num)
  have hpoint : spinCorrelation ν z ≤ D * Z^2 / (r / n) := by
    calc
      _ ≤ A * boxSusceptibility ν (latticeRadius z) / r^3 :=
        havg z hr_nat
      _ = A * (boxSusceptibility ν (latticeRadius z) / r^2) / r := by
        field_simp [hr.ne']
      _ ≤ A * (K * (boxSusceptibility ν k / (k : ℝ)^2)) / r :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hir _ k hk hkr) hA.le) hr.le
      _ ≤ A * (K * (32^2 * (Z^2 * (n / c)))) / r :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsmall hK.le) hA.le) hr.le
      _ = _ := by dsimp [D]; field_simp [hr.ne', hn.ne', hc.ne']
  change (Z⁻¹ * a^3)^2 * spinCorrelation ν z ≤ D * a^6 / (r / n)
  calc
    _ ≤ (Z⁻¹ * a^3)^2 * (D * Z^2 / (r / n)) :=
      mul_le_mul_of_nonneg_left hpoint (sq_nonneg _)
    _ = _ := by field_simp [hZ.ne', hr.ne', hn.ne']

/-- The published MMS comparison suffices for the pointwise decay estimate. -/
theorem selectionProbe_pointwise_decay {ν : CriticalState}
    (m : SelectionMMS ν) (hIR : SelectionSlidingInfrared ν) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 32 ≤ N → ∀ z : Site, N ≤ latticeRadius z →
      ((normalization ν.val selectionProbe ((N : ℝ)⁻¹))⁻¹ * ((N : ℝ)⁻¹)^3)^2 *
        spinCorrelation ν z ≤ D * ((N : ℝ)⁻¹)^6 / ((latticeRadius z : ℝ) / (N : ℝ)) :=
  selectionProbe_pointwise_decay_of_boxAverage (m.boxAverage ν.spinCorrelation_nonneg) hIR

end ConstructiveQFT.Model.Ising3D.ScalingLimit
