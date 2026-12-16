module

public import UniqueCFT.Lattice.Strip.Window.Physical
public import UniqueCFT.Lattice.Strip.Window.Covariance
public import UniqueCFT.Lattice.Strip.Window.Subsequence
public import UniqueCFT.Lattice.Strip.Lower.Canonical

/-! The moving-width information rate for a realized tangent.
The limiting reading is determined by the bounded continuum bands.
All estimates on the lattice side apply to the critical free state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Entropy.Sweep QFTModel.Ising3D

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ν : CriticalState} {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {J : ℝ → ℝ → ℝ → ℝ} {N K r : ℕ → ℝ} {w : ℝ}

theorem Trials.rate (h : Trials Ω M K) (ν : CriticalState) (hm : Matched N K)
    (hv : Values Ω M J) (hr : Tendsto r atTop (𝓝 w)) (hw : 0 < w) :
    Tendsto (fun n => N n * stripGap (planeEntropy ν) (N n * r n)) atTop
      (𝓝 (canonicalRate J w)) :=
  planeStrip_canonical ν hm.source hr hw (h.fixedRectangles ν hm hv)

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Physical trial data and vacuum covariance already imply the rectangle
comparison with the canonical continuum reading. -/
theorem PhysicalWindows.fixed_of_rigid (h : PhysicalWindows ν μ E Ω M K)
    (hm : Matched N K) (hc : Rigid Ω M) :
    FixedRectangles (planeEntropy ν) (reading Ω M) N :=
  h.fixedRectangles hm (hc.values h.unit)

/-- The sampled width may move with the mesh. No continuity of the
continuum rate, diagonal exhaustion, or logarithmic convexity is assumed. -/
theorem PhysicalWindows.rate (h : PhysicalWindows ν μ E Ω M K) (hm : Matched N K)
    (hc : Rigid Ω M) (hr : Tendsto r atTop (𝓝 w)) (hw : 0 < w) :
    Tendsto (fun n => N n * stripGap (planeEntropy ν) (N n * r n)) atTop
      (𝓝 (canonicalRate (reading Ω M) w)) :=
  h.trials.rate ν hm (hc.values h.unit) hr hw

/-- The continuum square exhaustion yields the same reading. -/
theorem PhysicalWindows.square (h : PhysicalWindows ν μ E Ω M K) (hK : Tendsto K atTop atTop)
    (hc : Rigid Ω M) (hw : 0 < w) :
    Tendsto (fun L : ℝ => reading Ω M L L w / L) atTop (𝓝 (canonicalRate (reading Ω M) w)) :=
  planeStrip_square ν hK hw (h.fixed_of_rigid (Matched.refl hK) hc)

end UniqueCFT.StripWindow
end
