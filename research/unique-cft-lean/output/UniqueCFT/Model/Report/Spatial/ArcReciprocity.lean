module

public import UniqueCFT.Model.Report.Spatial.ArcWard
public import UniqueCFT.Model.Report.Spatial.ArcLower
public import UniqueCFT.Model.Report.Spatial.ArcLowerFamily
public import UniqueCFT.Model.Report.Null.PairProjection
public import UniqueCFT.Lattice.Report.Profile.PairUnit

/-! One pairing chosen before any jet specializes to the same
two-point kernel as the marks and posterior on that jet. Reciprocity
therefore gives balance for all the finite tests of the pairing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Lift
open _root_.UniqueCFT.Radial (scalarLevel)
open _root_.UniqueCFT.Rigidity.Arc (RealJet)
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

theorem arc_balance_of_ward (hu : L.state.PosteriorUnique)
    (ha : L.ArcWard hμ hcf hL hr) : L.ArcBalance hμ hcf hL hr := by
  intro A _ _ _ b z hz hf F ℓ H hℓ hH t _ ψ u v
  let c := RealJet.base t
  let d : Arc.Differential A (RealJet t) :=
    ⟨ψ,0,fun _ _ => by simp⟩
  let z' := ψ.toLinearMap.rTensor _ z
  have hz' := L.projected_origin b c ψ z hz
  have hf' := L.projected_drift b c ψ z hz hf
  obtain ⟨G,hM,hC,_⟩ := L.arc_lower_family hμ hcf hL hr b c d z hz F
  obtain ⟨Λ,B,hΛ,hB⟩ := L.arc_pair hμ hcf hL hr c z' hz' G
  obtain ⟨K,hK,hw⟩ := ha t z' hz' hf' G Λ hΛ
  have ht : Real.log (n:ℝ) ≠ 0 :=
    (Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast (show 1 < n from C.ratio))).ne'
  have he := hB.reciprocity hK hw ht G.scalarStep_nilpotent
  have hp := hH.map hB d.project (d.project.toLinearMap.rTensor _)
    (L.arc_mean_project hu b c ψ z hz hℓ hΛ)
    (F.pairSection_project d G (hM 3).symm)
    (F.pairTransfer_project d G (hC 3).symm)
  change d.project (H (F.scalarStep u) v) = d.project (H u (F.scalarStep v))
  rw [hp,hp,F.scalarStep_project d G (hC 3).symm,
    F.scalarStep_project d G (hC 3).symm,he]

end UniqueCFT.Report.Radial.CubeChart
end
