module

public import StressTensor.Magnetic
public import UniqueCFT.Lattice.Report.Response.PredictionBound
import UniqueCFT.Lattice.Observation.CellSupport

/-! Distinct physical centers admit a common shell radius in lattice
units. Its ratio to any displacement tending to zero is controlled by
the physical distances, even when some coordinates of the centers agree. -/

@[expose] public section
noncomputable section
namespace StressTensor.Spin

open Filter QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance
open UniqueCFT.Report.Response (arm)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology

variable {m : ℕ} {x : Config 2 m} {a : ℕ → ℝ} {s : ℝ}

/-- A fixed positive macroscopic distance small compared to all gaps.
In arities zero and one the gap condition is empty. -/
theorem physical_margin (hx : Function.Injective x) :
    ∃ s : ℝ, 0 < s ∧ ∀ i j, i ≠ j → 2 * s < dist (x i) (x j) := by
  have ht : Tendsto (fun s : ℝ => 2 * s) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).const_mul 2
  have he : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * s < dist (x i) (x j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    exact (ht.eventually_lt_const (dist_pos.mpr (hx.ne h))).mono fun _ hh _ => hh
  exact (eventually_mem_set.mpr self_mem_nhdsWithin |>.and he).exists

theorem discrete_margin (ha : IsVanishingMesh a)
    (hs : 0 < s) (hg : ∀ i j, i ≠ j → 2 * s < dist (x i) (x j))
    {p : ℕ → Fin m → Site}
    (hp : ∀ i, Tendsto (fun n => latticePoint (a n) (p n i)) atTop (𝓝 (x i))) :
    ∀ᶠ n in atTop, ∀ i j, i ≠ j → 2 * ⌊s / a n⌋₊ ≤ latticeRadius (p n i - p n j) := by
  have hR := tendsto_floor_distance ha hs (v := fun _ => s) tendsto_const_nhds
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ hn => (hn h).elim
  filter_upwards [(hR.const_mul 2).eventually_lt ((hp i).dist (hp j)) (hg i j h)] with n hn
  intro _
  change 2 * (a n * (⌊s / a n⌋₊ : ℝ)) < dist (latticePoint (a n) (p n i))
    (latticePoint (a n) (p n j)) at hn
  rw [Observation.site_distance (ha.1 n), mul_left_comm] at hn
  have hh := (lt_of_mul_lt_mul_left hn (ha.1 n).le).le
  exact_mod_cast hh

/-- Simultaneous room for the two scales in a single-site movement.
Adding one lattice step keeps the inner radius positive for a zero shift. -/
theorem vanishing_displacement (ha : IsVanishingMesh a) (hs : 0 < s)
    {u v : ℕ → Site} {w : Point 2}
    (hu : Tendsto (fun n => latticePoint (a n) (u n)) atTop (𝓝 w))
    (hv : Tendsto (fun n => latticePoint (a n) (v n)) atTop (𝓝 w)) :
    let r := fun n => latticeRadius (v n - u n) + 1
    let R := fun n => ⌊s / a n⌋₊
    Tendsto (fun n => (r n : ℝ) / R n) atTop (𝓝 0) ∧
      ∀ b : ℕ, ∀ᶠ n in atTop, b * r n ≤ R n := by
  intro r R
  have hR : Tendsto (fun n => a n * R n) atTop (𝓝 s) :=
    tendsto_floor_distance ha hs (v := fun _ => s) tendsto_const_nhds
  have hr : Tendsto (fun n => a n * r n) atTop (𝓝 0) := by
    have hd := (hv.dist hu).add ha.2
    rw [dist_self, add_zero] at hd
    refine hd.congr fun n => ?_
    simp only [r, Observation.site_distance (ha.1 n), Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  constructor
  · have h := hr.div hR hs.ne'
    rw [zero_div] at h
    exact h.congr fun n => mul_div_mul_left _ _ (ha.1 n).ne'
  intro b
  have h := hr.const_mul (b : ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt hR hs] with n hn
  change (b : ℝ) * (a n * r n) < a n * R n at hn
  rw [mul_left_comm] at hn
  have hh := (lt_of_mul_lt_mul_left hn (ha.1 n).le).le
  exact_mod_cast hh

theorem normalized_arm {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {Δ : ℝ} (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ)
    (hc : IsNormalizedConformalField μ Δ) (ha : IsVanishingMesh a) (hs : 0 < s) :
    Tendsto (fun n => (z (a n) : ℝ) * arm ν ⌊s / a n⌋₊) atTop
      (𝓝 (Real.sqrt (s ^ (-2 * Δ)))) := by
  have hmesh : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩
  have h := ((axial_limit hl hn hc hs (v := fun _ => s) tendsto_const_nhds).comp hmesh).sqrt
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (z (a n)).property.le]
  rfl

end StressTensor.Spin
end
