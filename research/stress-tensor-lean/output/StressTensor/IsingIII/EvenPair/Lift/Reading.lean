module

public import StressTensor.IsingIII.EvenPair.Net.Lift
public import StressTensor.IsingIII.EvenPair.Wave
public import UniqueCFT.Conformal.Radial.Ball
import StressTensor.IsingIII.EvenPair.Sensor.Main
import StressTensor.Shear.Cube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One local reading for every sufficiently high measuring plane.
The disk lift and its representative are chosen before the height and
the exterior test. The only spatial separation used here is between
the two enlarged disks. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair

open Filter Metric Set UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain UniqueCFT.Diamond.Domain.Magnetic
open UniqueCFT.Radial (insideAt)
open UniqueCFT.Entropy.Planar (Records)
open RealTime (Bulk record record_mono above)
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} {z : ℝ → NormalizationFactor} {Δ : ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ)
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile) (P : GNS.space R →L[ℂ] GNS.space R)
    (hP : IsSelfAdjoint P) (hv : P (GNS.vacuum R) = GNS.vacuum R)
    (hL : Generation.Wedge.Lifts R P)

open UniqueCFT.Transfer (proxyBall farAbove)

private theorem proxy_inside (X : Plane.Place) {r : ℝ} (hr : 0 < r) :
    proxyBall (Plane.planar X) (2 * (3*r)) ⊆ insideAt (Plane.join 0 X) (128*r) := by
  intro y hy
  have hd := mem_ball.mp hy
  rw [Plane.lift_planar, dist_eq_norm] at hd
  exact (Shear.radius_bound _).trans_lt (by linarith only [hd, hr])

private theorem above_far (X : Plane.Place) {r t : ℝ} (hr : 0 < r) (ht : 42*r < t) :
    above t ⊆ farAbove (Plane.planar X) (2 * (3*r)) := by
  intro y hy
  change t < y 0 at hy
  refine ⟨by linarith, ?_⟩
  rw [Plane.lift_planar]
  have hd := dist_le_pi_dist y (Plane.join 0 X) 0
  rw [Real.dist_eq, Plane.join_zero, sub_zero] at hd
  linarith only [hd, le_abs_self (y 0), hy, ht]

include h hP hv hL in
/-- A single bulk representative gives the exact heated compression
on every plane above the two proxy balls. -/
theorem exists_disk_wave (D : Records (Probe.law μ p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y : Plane.Place) (r : ℝ), 0 < r →
      600*r < dist (Plane.planar X) (Plane.planar Y) →
      ∀ A ∈ planeNet M hμ D (ball (Plane.planar X) (3*r)),
      ∀ B ∈ planeNet M hμ D (ball (Plane.planar Y) (3*r)),
      ∃ W ∈ record (Probe.law μ p)
        (insideAt (Plane.join 0 X) (128*r) ∪ insideAt (Plane.join 0 Y) (128*r)),
        ‖W‖ ≤ C * (‖A‖ * ‖B‖ + 1) ∧ ∀ t : ℝ, 42*r < t →
          wave M hμ t W = (timeHeat R).T t (P (A (B (GNS.vacuum R)))) := by
  obtain ⟨C, hC, hc⟩ := Sensor.exists_complex_proxy ν
  have hc₀ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C, hc₀, ?_⟩
  intro X Y r hr hxy A hA B hB
  obtain ⟨T, hT, hn, he⟩ := planeNet_lift h M hμ D hP hv hL (by positivity : 0 < 3*r) hA hB
  obtain ⟨W, hw, hn', hp⟩ := hc hμ D (Plane.planar X) (Plane.planar Y)
    (by positivity : 0 < 2 * (3*r)) (by linarith only [hxy]) T hT
  refine ⟨W, record_mono (union_subset_union (proxy_inside X hr) (proxy_inside Y hr)) hw,
    hn'.trans (mul_le_mul_of_nonneg_left (add_le_add hn le_rfl) hc₀), ?_⟩
  intro t ht
  rw [← wave_plane M hμ (by linarith only [hr, ht] : 0 ≤ t)]
  apply wave_eq
  intro b hb
  rw [← he]
  exact hp b (record_mono (subset_inter (above_far X hr ht) (above_far Y hr ht)) hb)

#check @exists_disk_wave
#print axioms exists_disk_wave

end StressTensor.IsingIII.EvenPair
end
