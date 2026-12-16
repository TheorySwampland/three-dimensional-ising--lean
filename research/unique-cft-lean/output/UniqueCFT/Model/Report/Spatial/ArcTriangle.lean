module

public import UniqueCFT.Model.Report.Spatial.ArcOrder
public import UniqueCFT.Model.Report.Spatial.ArcExtend
public import UniqueCFT.Model.Report.Spatial.ArcLowerFamily
public import UniqueCFT.Lattice.Report.Arc.JetTriangle

/-! Descend from the top arc to the preceding real jet and then
extend the resulting Ward identities to the tangent algebra. The
triangle of algebra maps commutes on the actual level-three operators. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Lift
open _root_.UniqueCFT.Radial (scalarLevel level)
open _root_.UniqueCFT.Rigidity.Arc (RealJet TangentJet)
open scoped Classical TensorProduct RealInnerProductSpace

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V} (L : CubeChart D C x)
    {mesh : ℕ → ℝ} {R : ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Local L.state.K R) (hr : R < 1/2)

theorem lower_ward_of_triangle (hu : L.state.PosteriorUnique)
    {A B S : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [CommRing S] [Algebra ℝ S] [FiniteDimensional ℝ S]
    (b : Base A) (c : Base B) (s : Base S)
    (p : Arc.Differential A B) (e : Arc.Differential B S) (d : Arc.Differential A S)
    (hd : ∀ a, e.project (p.project a) = d.project a) (m : ℕ)
    (hm : c.order = m) (hw : L.KernelWard hμ hcf hL hr c m) :
    L.LowerWard hμ hcf hL hr b s d (m+1) := by
  intro ι _ _ _ z hz hf F G hM hC Λ hΛ
  let y := p.project.toLinearMap.rTensor _ z
  have hy := L.projected_origin b c p.project z hz
  have hy' := L.projected_drift b c p.project z hz hf
  obtain ⟨J,hJ,hJ',_⟩ := L.arc_lower_family hμ hcf hL hr b c p z hz F
  obtain ⟨ℓ,hℓ⟩ := L.arc_stationary_of_family hμ hcf hL hr c y hy J
  have hen : (J.scalarStep-1)^m = 0 := hm ▸ J.scalarStep_nilpotent
  have h₀ := (hw ι y hy hy' J ℓ hℓ).succ hen
  exact L.arc_extend hμ hcf hL hr hu c s e y _ hy (p.throughTensor e d hd z) J G
    (p.triangle e d hd (hJ 3) hM).symm (p.triangle e d hd (hJ' 3) hC).symm hℓ hΛ h₀

theorem tangent_ward (hu : L.state.PosteriorUnique) (t : ℕ)
    (hw : L.AllWard hμ hcf hL hr t) : L.TangentWard hμ hcf hL hr t :=
  L.lower_ward_of_triangle hμ hcf hL hr hu (RealJet.base (t+1)) (RealJet.base t)
    (TangentJet.base t) (Arc.Differential.constantMap (RealJet.project t))
    (Arc.Differential.constantMap (TangentJet.embed t)) (RealJet.derivative t)
    (fun _ => rfl) (t+1) rfl hw

end UniqueCFT.Report.Radial.CubeChart
end
