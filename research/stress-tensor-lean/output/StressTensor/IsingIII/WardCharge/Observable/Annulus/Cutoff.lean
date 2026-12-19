module

public import StressTensor.Ward.Test
import StressTensor.IsingIII.WardCharge.Surface.Cutoff
import Mathlib.Tactic.Linarith

/-! A radial cutoff with room for shell predictions on both sides.
The strain of the cutoff translation vanishes on both constant regions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

/-- Center the smooth transition at radius 5r/2 and give it half-width r/4. -/
theorem exists_cutoff {r : ℝ} (hr : 0 < r) :
    ∃ χ : RealTest, HasCompactSupport ⇑χ ∧
      (∀ u, radius u ≤ 9 * r / 4 → χ u = 1) ∧
      (∀ u, 11 * r / 4 ≤ radius u → χ u = 0) := by
  have hε : 0 < r / 4 := by linarith
  obtain ⟨χ, hc, he, _⟩ := Surface.radial_cutoff 0 (r := 5 * r / 2)
    (by linarith) hε (by linarith)
  refine ⟨χ, hc, fun u hu => ?_, fun u hu => ?_⟩
  · rw [he, sub_zero]
    exact Surface.edge_left hε (by linarith only [hu])
  · rw [he, sub_zero]
    exact Surface.edge_right hε (by linarith only [hu])

private theorem strain_vanishes {χ : RealTest} {x : Point 2} {c : ℝ}
    (h : (χ : Point 2 → ℝ) =ᶠ[𝓝 x] fun _ => c) (v : Point 2) :
    x ∉ tsupport (strain (fun j => v j • χ)) := by
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_
  filter_upwards [h.eventuallyEq_nhds] with y hy
  have hd (i j : Fin 3) : partialTest i (v j • χ) y = 0 := by
    have he : (v j • χ : RealTest) =ᶠ[𝓝 y] (fun _ => v j * c : Point 2 → ℝ) := by
      filter_upwards [hy] with u hu
      rw [smul_apply, smul_eq_mul, hu]
    rw [Ward.partial_apply, he.fderiv_eq]
    simp
  ext i j
  simp [strain, hd]

/-- The full closed support lies between the two plateau radii. -/
theorem strain_support {r : ℝ} {χ : RealTest}
    (h₁ : ∀ u, radius u ≤ 9 * r / 4 → χ u = 1)
    (h₀ : ∀ u, 11 * r / 4 ≤ radius u → χ u = 0) (v : Point 2) :
    ∀ x ∈ tsupport (strain (fun j => v j • χ)),
      9 * r / 4 ≤ radius x ∧ radius x ≤ 11 * r / 4 := by
  intro x hx
  have ht := Surface.radius_continuous.tendsto x
  constructor
  · exact le_of_not_gt fun h => strain_vanishes (χ := χ) (c := 1)
      ((ht.eventually_lt_const h).mono fun y hy => h₁ y hy.le) v hx
  · exact le_of_not_gt fun h => strain_vanishes (χ := χ) (c := 0)
      ((ht.eventually_const_lt h).mono fun y hy => h₀ y hy.le) v hx

end StressTensor.IsingIII.WardCharge.Observable
end
