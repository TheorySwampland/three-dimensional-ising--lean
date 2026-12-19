module

public import StressTensor.IsingIII.EvenPair.Sensor.Report
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sensor lies between limiting radii 4t and 5t. One more distance
of order t separates the exact Gibbs wall from all other readings.
These comparisons use the sup norm on the lifted position space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Sensor

open MeasureTheory Filter Metric UniqueCFT UniqueCFT.Entropy
open UniqueCFT.Transfer UniqueCFT.Entropy.Transfer UniqueCFT.Mixing
open UniqueCFT.Coupling (localField localField_le law limit_law)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology RealInnerProductSpace

open UniqueCFT.Narrow.Germ (lift dist_of_lift)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {z w : ℂ} {t b δ : ℝ}

def step (a : ℕ → ℝ) (t : ℝ) (n : ℕ) := Disk.radius (a n) (t/2)

def wall (a : ℕ → ℝ) (t : ℝ) (n : ℕ) := 5 * step a t n

def origin (a : ℕ → ℝ) (z : ℂ) (n : ℕ) : Site := planeEmbed (Disk.center (a n) z)

theorem step_limit (ha : IsVanishingMesh a) (ht : 0 < t) :
    Tendsto (fun n => a n * (step a t n : ℝ)) atTop (𝓝 t) := by
  simpa only [step, show 2 * (t/2) = t by ring] using Disk.radius_limit ha (half_pos ht)

theorem wall_limit (ha : IsVanishingMesh a) (ht : 0 < t) :
    Tendsto (fun n => a n * (wall a t n : ℝ)) atTop (𝓝 (5*t)) := by
  simpa only [wall, Nat.cast_mul, Nat.cast_ofNat, mul_left_comm (a _) (5:ℝ)] using
    (step_limit ha ht).const_mul 5

theorem disk_report (Z : Realization ν p a μ) (z : ℂ) (ht : 0 < t)
    {V : Set Sharp.Position} (hv : proxyBall z t ⊆ V) (hδ : 0 < δ) :
    Nonempty (InteriorReport Z V (Disk.inside a z t) (origin a z) (wall a t) δ) := by
  let g := Disk.zone Z.limit.1 z ht
  have hy : g.x < 5*t := by
    change 2 * (2*t) < 5*t
    linarith only [ht]
  refine exists_report Z (fun x _ hh => hv (mem_ball.mpr ?_))
    g.ho g.hx hy g.hr (wall_limit Z.limit.1 ht) g.hi hδ
  change dist x (lift z) < 6*t
  exact hh.trans (by linarith only [ht])

private theorem close (hb : 0 < b) (hs : b < t) {i : Site}
    (hi : latticeRadius (i - planeEmbed (Disk.center b z)) ≤ 6 * Disk.radius b (t/2)) :
    dist (latticePoint b i) (lift z) < 7*t := by
  have h := (le_div_iff₀' hb).mp (Nat.floor_le
    (by have ht := hb.trans hs; positivity : 0 ≤ 2*(t/2)/b))
  have he : b * (Disk.radius b (t/2) : ℝ) ≤ 2*(t/2) := h
  apply (dist_triangle _ (latticePoint b (planeEmbed (Disk.center b z))) _).trans_lt
  rw [Observation.site_distance hb]
  have hn := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hi) hb.le
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_left_comm] at hn
  linarith only [he, hn, Disk.center_close hb z, hs]

theorem other_far {n : ℕ} (hn : 0 < a n) (hs : a n < t) (hz : 100*t < dist z w)
    {j : Site} (hj : latticeRadius (j - origin a w n) < wall a t n) :
    wall a t n + step a t n ≤ latticeRadius (j - origin a z n) := by
  by_contra! hh
  unfold wall at hj hh
  have hw := close (z := w) (i := j) hn hs
    (show latticeRadius (j - origin a w n) ≤ 6 * step a t n by omega)
  have hu := close (z := z) (i := j) hn hs
    (show latticeRadius (j - origin a z n) ≤ 6 * step a t n by omega)
  rw [dist_comm] at hu
  linarith only [hz, hw, hu, dist_of_lift z w, dist_triangle (lift z) (latticePoint (a n) j) (lift w),
    hn, hs]

theorem remote_far {n : ℕ} (hn : 0 < a n) (hs : a n < t)
    {j : Site} (hj : latticePoint (a n) j ∈ farAbove z t) :
    wall a t n + step a t n ≤ latticeRadius (j - origin a z n) := by
  by_contra! hh
  unfold wall at hh
  exact (close (z := z) (i := j) hn hs
    (show latticeRadius (j - origin a z n) ≤ 6 * step a t n by omega)).not_ge hj.2

end StressTensor.IsingIII.EvenPair.Sensor
end
