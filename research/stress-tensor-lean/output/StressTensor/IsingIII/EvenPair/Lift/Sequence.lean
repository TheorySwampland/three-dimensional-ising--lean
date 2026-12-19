module

public import StressTensor.IsingIII.EvenPair.Lift.Reading
public import StressTensor.IsingIII.EvenPair.Point.Main
public import UniqueCFT.Conformal.Magnetic.TraceCutoff
import Mathlib.Tactic.Choose

/-! Pick one reading per sufficiently narrow spatial window. The same
sequence realizes the limit at every fixed positive height because the
two geometric thresholds vanish with the width. -/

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
    (hT : ∀ t : ℝ, 0 ≤ t → ∀ x, P ((timeHeat R).T t x) = (timeHeat R).T t (P x))
    {K : CorrelationKernel} {X Y : Plane.Place}

include h hP hv hL hT

theorem exists_lifted_wave_of_approximation (D : Records (Probe.law μ p)) (hxy : X ≠ Y)
    {A B : ℕ → GNS.space R →L[ℂ] GNS.space R}
    (hA : ∀ n, A n ∈ planeNet M hμ D (ball (Plane.planar X) (3 * HeatField.scale n)))
    (hB : ∀ n, B n ∈ planeNet M hμ D (ball (Plane.planar Y) (3 * HeatField.scale n)))
    (ha : ∀ n, ‖A n‖ ≤ Plane.logHeight K (HeatField.scale n))
    (hb : ∀ n, ‖B n‖ ≤ Plane.logHeight K (HeatField.scale n))
    (herr : Tendsto (fun n => ‖A n (B n (GNS.vacuum R)) -
      Point.pair M hμ F (Point.window X n) (Point.window Y n)‖) atTop (𝓝 0)) :
    ∃ W : ℕ → Bulk (Probe.law μ p), ∃ C : ℝ, 0 ≤ C ∧
      (∀ᶠ n in atTop, W n ∈ record (Probe.law μ p)
        (insideAt (Plane.join 0 X) (128 * HeatField.scale n) ∪
          insideAt (Plane.join 0 Y) (128 * HeatField.scale n)) ∧
        ‖W n‖ ≤ C * (Plane.logHeight K (HeatField.scale n)^2 + 1)) ∧
      ∀ t : ℝ, 0 < t → Tendsto (fun n => wave M hμ t (W n)) atTop
        (𝓝 (P (Point.point M hμ F t X Y))) := by
  have hne : Plane.planar X ≠ Plane.planar Y := by
    intro he
    have hh := congrArg Plane.foot (congrArg Coupling.planeLift he)
    rw [Plane.lift_planar, Plane.lift_planar, Plane.foot_join, Plane.foot_join] at hh
    exact hxy hh
  have small (c : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ n in atTop, c * HeatField.scale n < d := by
    have ht := HeatField.scale_tendsto.const_mul c
    rw [mul_zero] at ht
    exact ht.eventually_lt_const hd
  obtain ⟨C, hC, hc⟩ := exists_disk_wave h M hμ P hP hv hL D
  have hex (n : ℕ) (hn : 600 * HeatField.scale n < dist (Plane.planar X) (Plane.planar Y)) :=
    hc X Y _ (HeatField.scale_mem n).1 hn (A n) (hA n) (B n) (hB n)
  choose! W hw hn he using hex
  refine ⟨W, C, hC, ?_, ?_⟩
  · filter_upwards [small 600 (dist_pos.mpr hne)] with n hs
    refine ⟨hw n hs, (hn n hs).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC)⟩
    rw [sq]
    exact mul_le_mul (ha n) (hb n) (norm_nonneg _) (Plane.logHeight_nonneg _ _)
  intro t ht
  have hz : Tendsto (fun n => A n (B n (GNS.vacuum R)) -
      Point.pair M hμ F (Point.window X n) (Point.window Y n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr herr
  have hd := (((timeHeat R).T t).continuous.tendsto 0).comp hz
  rw [map_zero] at hd
  have hl := hd.add (Point.point_limit M hμ F ht hxy)
  rw [zero_add] at hl
  refine ((P.continuous.tendsto _).comp hl).congr' ?_
  filter_upwards [small 600 (dist_pos.mpr hne), small 42 ht] with n hs ht'
  rw [Function.comp_apply, Function.comp_apply, map_sub, sub_add_cancel, hT t ht.le, he n hs t ht']

#check @exists_lifted_wave_of_approximation
#print axioms exists_lifted_wave_of_approximation

end StressTensor.IsingIII.EvenPair
end
