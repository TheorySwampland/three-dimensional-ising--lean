module

public import NonzeroQFT.JointMeasure
import Mathlib.MeasureTheory.Measure.Continuity

/-! Compact collision strips have vanishing joint measure as their width tends to zero. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- Configurations in a fixed set whose selected pair is at distance at most `r`. -/
def collisionStrip {n : ℕ} (K : Set (Config 2 n)) (i j : Fin n) (r : ℝ) :
    Set (Config 2 n) :=
  K ∩ {x | dist (x i) (x j) ≤ r}

theorem isClosed_collisionStrip {n : ℕ} {K : Set (Config 2 n)} (hK : IsClosed K)
    (i j : Fin n) (r : ℝ) : IsClosed (collisionStrip K i j r) :=
  hK.inter (isClosed_le ((continuous_apply i).dist (continuous_apply j)) continuous_const)

/-- A locally finite measure with no coincidence mass gives vanishing mass to a compact strip. -/
theorem tendsto_measure_collisionStrip {n : ℕ} {ρ : Measure (Config 2 n)}
    [IsFiniteMeasureOnCompacts ρ] {K : Set (Config 2 n)} (hK : IsCompact K)
    (hρ : ρ (coincidenceLocus 2 n) = 0) {i j : Fin n} (hij : i ≠ j) :
    Tendsto (fun r : ℝ => ρ (collisionStrip K i j r)) (𝓝 0) (𝓝 0) := by
  have hdiag (r : ℝ) (hr : r ≤ 0) : ρ (collisionStrip K i j r) = 0 := by
    apply measure_mono_null _ hρ
    intro x hx
    exact ⟨i, j, hij, dist_eq_zero.mp (le_antisymm (hx.2.trans hr) dist_nonneg)⟩
  have hinter : ρ (⋂ r > (0 : ℝ), collisionStrip K i j r) = 0 := by
    apply measure_mono_null _ hρ
    intro x hx
    have hdist : dist (x i) (x j) ≤ 0 := by
      by_contra! hpos
      have hx' := mem_iInter.mp (mem_iInter.mp hx (dist (x i) (x j) / 2)) (half_pos hpos)
      have hle : dist (x i) (x j) ≤ dist (x i) (x j) / 2 := hx'.2
      linarith
    exact ⟨i, j, hij, dist_eq_zero.mp (le_antisymm hdist dist_nonneg)⟩
  rw [← nhdsGT_sup_nhdsLE, tendsto_sup]
  constructor
  · rw [← hinter]
    exact tendsto_measure_biInter_gt
      (fun r _ => (isClosed_collisionStrip hK.isClosed i j r).nullMeasurableSet)
      (fun _ _ _ hab _ hx => ⟨hx.1, hx.2.trans hab⟩)
      ⟨1, zero_lt_one, (measure_mono inter_subset_left |>.trans_lt hK.measure_lt_top).ne⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hdiag r hr).symm

/-- The real-valued mass of a compact collision strip converges to zero. -/
theorem tendsto_measure_collisionStrip_real {n : ℕ} {ρ : Measure (Config 2 n)}
    [IsFiniteMeasureOnCompacts ρ] {K : Set (Config 2 n)} (hK : IsCompact K)
    (hρ : ρ (coincidenceLocus 2 n) = 0) {i j : Fin n} (hij : i ≠ j) :
    Tendsto (fun r : ℝ => ρ.real (collisionStrip K i j r)) (𝓝 0) (𝓝 0) := by
  change Tendsto (ENNReal.toReal ∘ fun r => ρ (collisionStrip K i j r)) (𝓝 0) (𝓝 0)
  simpa only [ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_measure_collisionStrip hK hρ hij)

private theorem collisionBand_eq_iUnion {n : ℕ} (K : Set (Config 2 n)) (r : ℝ) :
    K ∩ {x | ∃ i j : Fin n, i ≠ j ∧ dist (x i) (x j) ≤ r} =
      ⋃ p : {p : Fin n × Fin n // p.1 ≠ p.2}, collisionStrip K p.1.1 p.1.2 r := by
  ext x
  constructor
  · rintro ⟨hx, i, j, hij, hr⟩
    exact mem_iUnion.mpr ⟨⟨(i, j), hij⟩, hx, hr⟩
  · intro hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp hx
    exact ⟨hp.1, p.1.1, p.1.2, p.2, hp.2⟩

/-- The configurations in a closed set with a pair within distance `r` form a closed set. -/
theorem isClosed_collisionBand {n : ℕ} {K : Set (Config 2 n)} (hK : IsClosed K) (r : ℝ) :
    IsClosed (K ∩ {x | ∃ i j : Fin n, i ≠ j ∧ dist (x i) (x j) ≤ r}) := by
  rw [collisionBand_eq_iUnion]
  exact isClosed_iUnion_of_finite fun p => isClosed_collisionStrip hK p.1.1 p.1.2 r

/-- The joint mass of a compact neighborhood of all coincidence diagonals vanishes. -/
theorem tendsto_measure_collisionBand {n : ℕ} {ρ : Measure (Config 2 n)}
    [IsFiniteMeasureOnCompacts ρ] {K : Set (Config 2 n)} (hK : IsCompact K)
    (hρ : ρ (coincidenceLocus 2 n) = 0) :
    Tendsto (fun r : ℝ => ρ (K ∩ {x | ∃ i j : Fin n, i ≠ j ∧ dist (x i) (x j) ≤ r}))
      (𝓝 0) (𝓝 0) := by
  classical
  let Pair := {p : Fin n × Fin n // p.1 ≠ p.2}
  have hsum : Tendsto (fun r : ℝ => ∑ p : Pair, ρ (collisionStrip K p.1.1 p.1.2 r))
      (𝓝 0) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (Finset.univ (α := Pair)) fun p _ =>
        tendsto_measure_collisionStrip hK hρ p.2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun r => ?_)
  rw [collisionBand_eq_iUnion]
  exact measure_iUnion_fintype_le ρ _

/-- The real-valued joint mass of the compact collision neighborhood tends to zero. -/
theorem tendsto_measure_collisionBand_real {n : ℕ} {ρ : Measure (Config 2 n)}
    [IsFiniteMeasureOnCompacts ρ] {K : Set (Config 2 n)} (hK : IsCompact K)
    (hρ : ρ (coincidenceLocus 2 n) = 0) :
    Tendsto (fun r : ℝ => ρ.real (K ∩ {x | ∃ i j : Fin n, i ≠ j ∧ dist (x i) (x j) ≤ r}))
      (𝓝 0) (𝓝 0) := by
  change Tendsto (ENNReal.toReal ∘ fun r =>
    ρ (K ∩ {x | ∃ i j : Fin n, i ≠ j ∧ dist (x i) (x j) ≤ r})) (𝓝 0) (𝓝 0)
  simpa only [ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_measure_collisionBand hK hρ)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
