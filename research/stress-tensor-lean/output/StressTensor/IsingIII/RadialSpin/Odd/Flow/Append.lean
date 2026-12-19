module

public import StressTensor.IsingIII.RadialSpin.Odd.Flow.Group
public import StressTensor.IsingIII.RadialSpin.Odd.Basic
import Mathlib.Tactic.Linarith

/-! Two independent inner and outer radii give a single list of separated
magnetic slots. A third radius fits uniformly at any point in the annulus. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {n m : ℕ} {y : Config 2 n} {z' : Config 2 m} {r t s : ℝ}
    (hy : FlowGroup y r (inside (1/16))) (hz : FlowGroup z' t (outside 1))

include hy hz

theorem flow_radius_pos (i : Fin (n+m)) :
    0 < Fin.append (fun _ : Fin n => r) (fun _ : Fin m => t) i := by
  cases i using Fin.addCases with
  | left i => simpa only [Fin.append_left] using hy.pos
  | right i => simpa only [Fin.append_right] using hz.pos

private theorem flow_radius_cross (i : Fin n) (j : Fin m) :
    4 * (r + t) < radius (y i - z' j) := by
  have h := radius_triangle (z' j) (y i) 0
  rw [sub_zero, sub_zero, radius_sub] at h
  have hi : radius (y i) < 1/16 := hy.mem i
  have hj : 1 < radius (z' j) := hz.mem j
  linarith only [h, hi, hj, hy.small, hz.small]

theorem flow_radius_apart (i j : Fin (n+m)) (hij : i ≠ j) :
    4 * (Fin.append (fun _ : Fin n => r) (fun _ : Fin m => t) i +
      Fin.append (fun _ : Fin n => r) (fun _ : Fin m => t) j) <
      radius (Fin.append y z' i - Fin.append y z' j) := by
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right]
  · rename_i i j
    linarith only [hy.apart i j (fun he => hij (congrArg (Fin.castAdd m) he))]
  · exact flow_radius_cross hy hz _ _
  · rw [add_comm t, radius_sub]
    exact flow_radius_cross hy hz _ _
  · rename_i i j
    linarith only [hz.apart i j (fun he => hij (congrArg (Fin.natAdd n) he))]

theorem flow_radius_window (hs : s ≤ 1/1024) {q : Point 2}
    (hq : 1/8 < radius q ∧ radius q < 1/4) (i : Fin (n+m)) :
    4 * (s + Fin.append (fun _ : Fin n => r) (fun _ : Fin m => t) i) <
      radius (q - Fin.append y z' i) := by
  cases i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    have hi : radius (y i) < 1/16 := hy.mem i
    have h := radius_triangle q (y i) 0
    rw [sub_zero, sub_zero] at h
    linarith only [h, hi, hq.1, hs, hy.small]
  | right j =>
    simp only [Fin.append_right]
    have hj : 1 < radius (z' j) := hz.mem j
    have h := radius_triangle (z' j) q 0
    rw [sub_zero, sub_zero, radius_sub] at h
    linarith only [h, hj, hq.2, hs, hz.small]

omit hy hz in
theorem flow_product_ae {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) {u : Space μ} (hu : Mode hs Δ u)
    (y : Config 2 n) (z' : Config 2 m) (r t : ℝ) :
    (fun ω => Density.magneticProduct hμ hs u hu y r ω *
      Density.magneticProduct hμ hs u hu z' t ω) =ᵐ[μ.toMeasure]
      fun ω => ∏ i, insertAt hμ hs Δ u (Fin.append y z' i)
        (Fin.append (fun _ : Fin n => r) (fun _ : Fin m => t) i) ω := by
  filter_upwards [Density.magneticProduct_ae hμ hs hu y r,
    Density.magneticProduct_ae hμ hs hu z' t] with ω hy' hz'
  rw [hy', hz', Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

end StressTensor.IsingIII.RadialSpin.Odd
