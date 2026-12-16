module

public import UniqueCFT.Lattice.Report.Arc.ProjectLimit
public import UniqueCFT.Lattice.Report.Arc.EraseScore
public import UniqueCFT.Lattice.Report.Arc.ReadLimit
public import UniqueCFT.Lattice.Report.Arc.Taper

/-! The response of the posterior with the two successive radial cutoffs
used by the marked derivative. Projection of the full posterior follows
from the finite conditional identity and uniqueness of coordinate limits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial Filter TensorProduct
open scoped Topology TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n : ℕ} {b : Base A} {c : Base B}
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

theorem taper_tends (hn : 2 ≤ n) (u : Position) :
    TendsOne (fun j => taper hn j u) :=
  ⟨taper_limit hn u,1,fun j => taper_bound hn j u⟩

theorem taper_cell_tends (hn : 2 ≤ n) (s : Site) :
    TendsOne (fun j => cellWeight (show 0 < n by omega) (taper hn (j+1) 0) s) := by
  simp only [taper_cell]
  exact taper_tends hn _

namespace Posterior

variable {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {T : Reading b n Y}
    {D : Differential A B} {V : Local B Y}

variable {H : Type} [AddCommGroup H] [Module ℝ H] {L : Local B Y →ₗ[B] Mark B H}

theorem marked_balance (hn : 2 ≤ n) (h : Solved w a q T)
    (c : Base B) (hr : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hV : Ratio w a V (D.dot.rTensor _ q))
    (hL : let _ := localTopology Y; ScalarRead L) (F : Local A Y)
    (l : Mark B H →ₗ[ℝ] ℝ) :
    let J := D.project.toLinearMap.rTensor _ F
    let R := reverse w a (D.project.toLinearMap.rTensor _ q) (T.project c D.project)
    let U := D.insertion c T R
    Tendsto (fun j => l (L (D.dotMap (reverse w a q T) J -
      balance n R U V (U 0 (unit B Y)) J (taper hn j 0)
        (cellWeight (show 0 < n by omega) (taper hn (j+1) 0))))) atTop (𝓝 0) := by
  intro J R U
  refine read_limit hL (fun u p => ?_) l
  have he := h.balance_limit c hr ho hV F
    (fun j => taper hn j 0)
    (fun j => cellWeight (show 0 < n by omega) (taper hn (j+1) 0))
    (taper_tends hn 0) (fun s _ => taper_cell_tends hn s) u p
  simp only [h.lower_reverse c D] at he
  exact he

end Posterior
end UniqueCFT.Report.Arc
end
