module

public import StressTensor.IsingIII.RadialSpin.Odd.Balance.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Cutoff.Rescale
import StressTensor.IsingIII.RadialSpin.Odd.Bind.Local
import UniqueCFT.Conformal.Radial.ProductRadius
import Mathlib.Tactic.Linarith

/-! For a bounded interior reading and a constant exterior reading,
weak conservation allows enlarging the outer cutoff. The insertion
radius can then grow with that cutoff without changing the pairing. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RadialSpin
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {d s B R L : ℝ} {J : Odd.Field μ} {χ : RealTest} {F : Ambient μ}

/-- The constant reading is local in every region. -/
theorem exterior_one_local (μ : FieldLaw) (U : Set (Point 2)) :
    Lp.const 2 μ.toMeasure (1 : ℝ) ∈ localSpace μ U :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr
    (aestronglyMeasurable_const.congr (Lp.coeFn_const 2 μ.toMeasure (1 : ℝ)).symm)

private theorem annulus_lower (hχ : Odd.Cutoff χ) (hR : 0 < R) (hL : 0 < L)
    (hRL : R ≤ L) {x : Point 2}
    (hx : x ∈ tsupport ⇑(Odd.rescale χ 0 R hχ.compact hR - Odd.rescale χ 0 L hχ.compact hL)) :
    R / 8 < radius (x - 0) := by
  by_contra! h
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  have he := hχ.rescale_one 0 hR (x := x) h
  have hf := hχ.rescale_one 0 hL (x := x) (by linarith only [h, hRL])
  filter_upwards [he, hf] with y hy hy'
  rw [sub_apply, hy, hy', sub_self, Pi.zero_apply]

/-- Enlarge the exterior integration sphere with insertion radius fixed. -/
theorem exterior_compare (hJ : Odd.Conserved hμ hcf.1 d J) (hχ : Odd.Cutoff χ)
    (hs : 0 < s) (hb : Bounded F) (hF : F ∈ localSpace μ (inside B))
    (hR : 0 < R) (hBR : 16 * B < R) (hsR : 1024 * s < R)
    (hL : 0 < L) (hRL : R ≤ L) (j : Fin 3) :
    Odd.moment hμ hcf.1 d J s (Odd.rescale χ 0 R hχ.compact hR) F
      (Lp.const 2 μ.toMeasure (1 : ℝ)) (fun _ => 1) j =
    Odd.moment hμ hcf.1 d J s (Odd.rescale χ 0 L hχ.compact hL) F
      (Lp.const 2 μ.toMeasure (1 : ℝ)) (fun _ => 1) j := by
  have hc := Odd.rescale_compact 0 hχ.compact hR
  have hc' := Odd.rescale_compact 0 hχ.compact hL
  rw [← sub_eq_zero, ← Odd.moment_sub hμ hcf.1 hJ.mode s hc hc' _ _ continuous_const]
  apply Odd.moment_zero hμ hcf hJ hs (hc.sub hc') hb _ (fun _ _ => exterior_one_local μ _)
  intro x hx
  have hx' := annulus_lower hχ hR hL hRL hx
  rw [← insideAt_zero] at hF
  exact localSpace_mono μ (separated_ball (by linarith only [hx', hBR, hsR, hR])) hF

/-- At the outer shell, the current can be tested at one fixed fraction
of its physical radius, with no new collision. -/
theorem exterior_radius (hJ : Odd.Conserved hμ hcf.1 d J) (hχ : Odd.Cutoff χ)
    (hs : 0 < s) (hF : F ∈ localSpace μ (inside B))
    (hR : 0 < R) (hBR : 16 * B < R) (hsR : 1024 * s < R) (j : Fin 3) :
    Odd.moment hμ hcf.1 d J s (Odd.rescale χ 0 R hχ.compact hR) F
      (Lp.const 2 μ.toMeasure (1 : ℝ)) (fun _ => 1) j =
    Odd.moment hμ hcf.1 d J (R * (1/1024)) (Odd.rescale χ 0 R hχ.compact hR) F
      (Lp.const 2 μ.toMeasure (1 : ℝ)) (fun _ => 1) j := by
  unfold Odd.moment
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ tsupport ⇑(partialTest i (Odd.rescale χ 0 R hχ.compact hR))
  · have hx' := (hχ.rescale_support 0 hR i hx).1
    have hi : F ∈ localSpace μ (outsideAt x (R * (1/1024))) := by
      rw [← insideAt_zero] at hF
      exact localSpace_mono μ (separated_ball (by linarith only [hx', hBR, hR])) hF
    rw [Odd.bind_insert_pair hμ hcf (hJ.mode i j) hs
      (by linarith only [hsR] : s ≤ R * (1/1024)) hi (exterior_one_local μ _)]
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero, mul_zero]

end StressTensor.IsingIII.EvenCurrent
end
