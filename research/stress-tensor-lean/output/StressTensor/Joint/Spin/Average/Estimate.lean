module

public import StressTensor.Joint.Spin.Average.Window
public import StressTensor.Spin.Shift
import UniqueCFT.Lattice.Observation.CellSupport

/-! A single microscopic comparison with an arbitrary observable outside
the boundary shell. The correction for lattice mass uses one arm,
so the divergent field multiplier never acts on the mass error alone. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint.Average

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Mixing UniqueCFT.Report.Response UniqueCFT.Transfer
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius IsUnitBumpAt)

variable {ν : CriticalState} {x : Site} {r R : ℕ} {K : ℝ}
    {S : Finset Site} {H : SpinConfiguration → ℝ} {a : ℝ}

/-- The center reading against a shell test costs a single magnetic arm. -/
theorem center (hR : 0 < R)
    (hbound : ∀ σ, |StressTensor.Spin.predicted ν R x σ| ≤ K * arm ν R)
    (hH : SpinLocal S H) (hS : ∀ y ∈ S, R ≤ latticeRadius (y - x)) :
    |∫ σ, spinValue σ x * H σ ∂ν.val.toMeasure| ≤ K * arm ν R * size ν H := by
  change _ ≤ K * arm ν R * ∫ σ, |H σ| ∂ν.val.toMeasure
  rw [← StressTensor.Spin.predict_one ν hR x hH hS, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono ?_ ?_ ?_)
  · exact (((StressTensor.Spin.predicted_local ν R x).product hH).integrable ν.val).abs
  · exact (hH.integrable ν.val).abs.const_mul _
  intro σ
  exact (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hbound σ) (abs_nonneg _))

/-- The displacement and the observation point may each move by half
the prescribed physical margin. -/
theorem inside {o : Point 2} {δ : ℝ} {f : RealTest}
    (ha : 0 < a) (hf : IsUnitBumpAt f o (δ / 2))
    (hx : dist (latticePoint a x) o < δ / 2)
    (y : Site) (hy : f (latticePoint a y) ≠ 0) :
    latticeRadius (y - x) ≤ ⌊δ / a⌋₊ := by
  have hdist := (dist_triangle_right (latticePoint a y) (latticePoint a x) o).trans
    (add_le_add (Metric.mem_closedBall.mp (hf.support hy)) hx.le)
  rw [UniqueCFT.Observation.site_distance ha, add_halves] at hdist
  exact Nat.le_floor ((le_div_iff₀' ha).mpr hdist)

/-- The uniform finite-mesh estimate. Any exterior spin test can be
chosen after seeing the mesh. The constants do not depend on the test. -/
theorem estimate (ν : CriticalState) :
    ∃ (b : ℕ) (K C ζ : ℝ), 0 < b ∧ 0 < K ∧ 0 < C ∧ 0 < ζ ∧
      ∀ (z : ℝ → NormalizationFactor) {a δ ρ : ℝ}, 0 < a →
      0 < ⌊δ / a⌋₊ → b * ⌊δ / a⌋₊ ≤ ⌊ρ / a⌋₊ →
      ∀ (o : Point 2) (f : RealTest), IsUnitBumpAt f o (δ / 2) →
      ∀ x : Site, dist (latticePoint a x) o < δ / 2 →
      ∀ (S : Finset Site) (H : SpinConfiguration → ℝ), SpinLocal S H →
        (∀ y ∈ S, ⌊ρ / a⌋₊ ≤ latticeRadius (y - x)) →
        |∫ σ, (magnetic z a x σ - (z a : ℝ) * rawMagnetization a σ f) * H σ ∂ν.val.toMeasure| ≤
          (|1 - mass a f| * K + mass a f * (C * ((⌊δ / a⌋₊ : ℝ) / ⌊ρ / a⌋₊)^ζ)) *
            ((z a : ℝ) * arm ν ⌊ρ / a⌋₊) * size ν H := by
  obtain ⟨b, C, ζ, hb, hC, hζ, hd⟩ := StressTensor.Spin.shift ν
  obtain ⟨d, K, hd', hK, hp⟩ := StressTensor.Spin.predicted_bound ν
  refine ⟨max b d, K, C, ζ, hb.trans_le (le_max_left _ _), hK, hC, hζ, ?_⟩
  intro z a δ ρ ha hr hR o f hf x hx S H hH hS
  have hrR := (Nat.mul_le_mul_right _ (le_max_left b d)).trans hR
  have hdR : d ≤ ⌊ρ / a⌋₊ :=
    (le_max_right b d).trans ((Nat.le_mul_of_pos_right _ hr).trans hR)
  have h₁ := center (hd'.trans_le hdR) (hp _ hdR x) hH hS
  have h₂ := fun y hy => hd _ _ hr hrR x y (inside ha hf hx y hy) S H hH hS
  refine (compare z ha hf.hasCompactSupport hf.nonneg hH h₁ h₂).trans_eq ?_
  ring

end StressTensor.Joint.Average
end
