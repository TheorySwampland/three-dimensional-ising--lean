module

public import UniqueCFT.Model.Report.AnalyticRaw
public import UniqueCFT.Lattice.Report.Arc.Jet

/-! The strong analytic germ before the two reversal projections.
A single ultrafilter works for every order, direction and radial
coordinate, and hence for all finite residue algebras. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open Filter Null QFTModel.Ising3D
open scoped TensorProduct Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}

set_option synthInstance.maxHeartbeats 100000

structure JetChart (D : Step P n w a) (B : BlockMap P n w a D.slot D.parameter)
    (q₀ : Space P.menu.A) extends AnalyticChart D B q₀ where
  raw : E → E
  rotate : E →L[ℝ] E
  rotate_embed : ∀ u, J (rotate u) = Projection.symmetry P w a (J u)
  formula : R = rotate ∘ raw ∘ rotate
  raw_analytic : AnalyticAt ℝ raw x
  U : Ultrafilter ℕ
  cofinal : (U : Filter ℕ) ≤ atTop
  jet : ∀ k, ∀ v : Fin k → E, ∀ b : Site → P.menu.A,
    Tendsto (fun j => iteratedFDeriv ℝ k (D.trial (8*j) b) (J x) (J ∘ v)) U
      (𝓝 (read w b (J (iteratedFDeriv ℝ k raw x v))))

  faithful : ∀ u v : E, (∀ b, read w b (J u) = read w b (J v)) → u = v

namespace JetChart

variable {D : Step P n w a} {B : BlockMap P n w a D.slot D.parameter}
    {q₀ : Space P.menu.A} (M : JetChart D B q₀)

theorem rotate_fixed (hq : q₀ ∈ B.domain) : M.rotate M.x = M.x :=
  M.injective ((M.rotate_embed M.x).trans
    (Projection.symmetry_states (B.source (M.point.symm ▸ hq))))

theorem coordinate_limit {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (q : A ⊗[ℝ] M.E) (hq : coefficient b.residue.toLinearMap q = M.x)
    (h : M.E) (l : A →ₗ[ℝ] ℝ) (z : Site → P.menu.A) :
    Tendsto (fun j => l (Arc.taylor b (M.J.toLinearMap.baseChange A q)
      (fun u => fderiv ℝ (D.trial (8*j) z) u (M.J h)))) M.U
      (𝓝 (l (Arc.taylor b q (fun u => read w z (M.J (fderiv ℝ M.raw u h)))))) :=
  Arc.derivative_limit b q M.J ((read w z).comp M.J) l hq M.raw_analytic
    (fun j => D.trial_analytic (8*j) z _) (fun k v => M.jet k v z) h

end JetChart
end UniqueCFT.Report.Radial
end
