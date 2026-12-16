module

public import UniqueCFT.Lattice.Report.Speed.Estimate
public import UniqueCFT.Lattice.Report.ReverseSourceBox
public import UniqueCFT.Lattice.Report.ReverseExteriorLimit
import NonzeroQFT.AtlasUpperCubeGeometry

/-! In the limit of a growing record each individual site term in
the derivative becomes an expectation under the physical reverse
kernel. The two terms use different readings but the same kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n s : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    (u : Space P.menu.A) (x : Site → P.menu.A) (f : (Site → P.menu.A) → ℝ)

def reverse (f : (Site → P.menu.A) → ℝ) (x : Site → P.menu.A) :=
  limUnder atTop (fun j => D.expect j x u f)

def fineTerm (h : Space P.menu.A) (i : Site) :=
  D.reverse u (source w a h i) x - D.reverse u (source w a h i) (changed a x)

def ruleTerm (h : Space P.menu.A) (k : Site) :=
  D.reverse u (D.response x u h k) x -
    D.reverse u (D.response (changed a x) u h k) (changed a x)

namespace Realized

variable {D} {W : Allowed P s} {Y : Allowed P (s*n)} (hy : D.Realized W Y)
    {C : ℝ} {v : Weight} {f : (Site → P.menu.A) → ℝ}

include hy in
theorem expect_limit (hf : BoxBound v C f) :
    Tendsto (fun j => D.expect j x (W.radial w a) f) atTop
      (𝓝 (W.reverse D.positive (D.gain (W.radial w a)) D.slot a f x)) := by
  rw [← hy.2]
  refine (hy.1.exterior_limit a hf x (fun _ => a) (fun _ _ => a)).congr fun j => ?_
  rw [expect,hy.posterior_eq]
  rfl

include hy in
theorem reverse_eq (hf : BoxBound v C f) :
    D.reverse (W.radial w a) f x =
      W.reverse D.positive (D.gain (W.radial w a)) D.slot a f x :=
  tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_,hy.expect_limit x hf⟩) (hy.expect_limit x hf)

include hy in
theorem expect_reverse (hf : BoxBound v C f) :
    Tendsto (fun j => D.expect j x (W.radial w a) f) atTop (𝓝 (D.reverse (W.radial w a) f x)) :=
  tendsto_nhds_limUnder ⟨_,hy.expect_limit x hf⟩

include hy in
theorem micro_limit (h : Space P.menu.A) (i : Site) :
    Tendsto (fun j => D.microGap j x (W.radial w a) h i) atTop
      (𝓝 (D.fineTerm (W.radial w a) x h i)) := by
  have hf := source_boxBound w a h i (n := latticeRadius i)
    (mem_box_iff_latticeRadius_le.mpr le_rfl)
  exact (hy.expect_reverse x hf).sub (hy.expect_reverse (changed a x) hf)

include hy in
theorem coarse_limit (h : Space P.menu.A) (k : Site) :
    Tendsto (fun j => D.coarseGap j x (W.radial w a) h k) atTop
      (𝓝 (D.ruleTerm (W.radial w a) x h k)) := by
  have : Nonempty P.menu.A := ⟨a⟩
  obtain ⟨_,hf⟩ := (D.response_reads x (W.radial w a) h k).boxBound w
  obtain ⟨_,hg⟩ := (D.response_reads (changed a x) (W.radial w a) h k).boxBound w
  exact (hy.expect_reverse x hf).sub (hy.expect_reverse (changed a x) hg)

end Realized
end UniqueCFT.Report.Radial.Step
end
