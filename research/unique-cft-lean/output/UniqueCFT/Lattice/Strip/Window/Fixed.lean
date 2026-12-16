module

public import UniqueCFT.Lattice.Strip.Window.Transfer
public import UniqueCFT.Entropy.Strip.Offset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Matching the fixed-width strip transfer interface.
The positive margin is chosen in physical units before the mesh or
the thermodynamic volume is selected. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Entropy.Sweep QFTModel.Ising3D

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {J : ℝ → ℝ → ℝ → ℝ}
  {N K : ℕ → ℝ}

namespace Trials

theorem rectangle_upper (h : Trials Ω M K) (ν : CriticalState) (hm : Matched N K)
    (hv : Values Ω M J) (w : ℝ) (hw : 0 < w) :
    RectangleUpper (planeEntropy ν) J N (fun _ => w) w := by
  intro D L Z ε hD hL hZ he hg y hy
  let p := Panels.standard (D * w) (L * w) (Z * w)
    (mul_pos hD hw) (mul_pos hL hw) (mul_pos hZ hw)
  have hu := h.mean_upper ν hm (p.inside_grow he hg) (fun a => (hv (p.grow _ he hg) a).le) hy
  filter_upwards [hu] with n hn
  rw [mul_left_comm D, mul_left_comm L, mul_left_comm Z]
  rw [← Panels.standard_average ν (mul_pos hD hw) (mul_pos hL hw) (mul_pos hZ hw)]
  exact hn

theorem rectangle_lower (h : Trials Ω M K) (ν : CriticalState) (hm : Matched N K)
    (hv : Values Ω M J) (w : ℝ) (hw : 0 < w) :
    RectangleLower (planeEntropy ν) J N (fun _ => w) w := by
  intro D L ε hD hL he y hy
  have hd : 0 < D + 2 * ε := by positivity
  have hl : 0 < L + 2 * ε := by positivity
  let p : Panels := ⟨ε, -ε, D, L, w + 2 * ε, hD, hL, by positivity⟩
  let q := Panels.standard _ _ _ hd hl hw
  have hpq : p.Inside q := by
    simp only [Panels.Inside, p, q, Panels.standard]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hl' := h.mean_lower ν hm hpq (fun a => (hv p a).ge) hy
  filter_upwards [hl'] with n hn
  rw [← Panels.standard_average ν hd hl hw]
  exact hn

theorem fixedRectangles (h : Trials Ω M K) (ν : CriticalState) (hm : Matched N K)
    (hv : Values Ω M J) : FixedRectangles (planeEntropy ν) J N :=
  ⟨h.rectangle_upper ν hm hv, h.rectangle_lower ν hm hv⟩

/-- Integer meshes suffice for the trial data along any real sequence
when the corresponding integer scale is obtained by flooring it. -/
theorem fixedRectangles_floor (h : Trials Ω M (fun n => (⌊N n⌋₊ : ℝ))) (ν : CriticalState)
    (hN : Tendsto N atTop atTop) (hv : Values Ω M J) :
    FixedRectangles (planeEntropy ν) J N :=
  h.fixedRectangles ν (Matched.floor hN) hv

end Trials

end UniqueCFT.StripWindow
end
