module

public import UniqueCFT.Lattice.Report.Arc.Transmit
public import UniqueCFT.Lattice.Report.Null.ProjectedShift

/-! Two density representatives of a single tangent produce the
same projected reading. If one is the one-step transport of the
other, the projected reading has multiplier exactly the block volume. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null
open _root_.UniqueCFT.Report.Radial (Weight Space)
open scoped TensorProduct

variable {A H N K Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup H] [Module A H] [AddCommGroup N] [Module A N]
    [AddCommGroup K] [Module A K] [Fintype Y] {w : Weight} {a : Y} {n : ℕ}
    {B : Base A} {D : Mode A (Local A Y) N H} {P : System B D}
    {V I : Local A Y} {u : A ⊗[ℝ] Space Y}
    {R : Module.End A (Local A Y)}

theorem projected_density (m : Marker P) (π : H →ₗ[A] K) (j : K →ₗ[A] H)
    (hR : P.R = R) (hc : ∀ y, π (m.C y) = π (m.C (j (π y))))
    (h₁ : m.L (unit A Y) = 0)
    (ht : ∀ i x, π (m.L (shiftA A Y i x)) = π (m.L x))
    (hi : I ∈ LinearMap.range P.σ)
    (hV : Ratio w a V u) (hT : Ratio w a (transported n R V I) u) :
    π (m.L V) = (n:A)^3 • π (m.C (m.L V)) := by
  subst R
  let L := π.comp m.L
  let C := π.comp (m.C.comp j)
  have hl : L (unit A Y) = 0 := by unfold L; rw [LinearMap.comp_apply,h₁,map_zero]
  have hi' : L I = 0 := by
    unfold L
    rw [LinearMap.comp_apply,m.toReadout.kill_range hi,map_zero]
  have hL (x) : L (P.R x) = C (L x) := m.projected_transfer π j hc x
  have he := (hV.descend hl ht).symm.trans (hT.ordered.transmit hl ht hL hi')
  exact he.trans (congrArg ((n:A)^3 • ·) (hc (m.L V)).symm)

end UniqueCFT.Report.Arc
end
