module

public import UniqueCFT.Model.Report.Spatial.ArcVelocity
public import UniqueCFT.Model.Report.Null.ArcInclusion
public import UniqueCFT.Model.Report.Profile.FrameTransfer

/-! The unprojected tangent coefficient has the exact third-level
eigenvalue in the common normed coordinates of the exterior kernels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Arc
open _root_.UniqueCFT.Radial (scalarLevel)
open UniqueCFT.Report.Profile.Frame (coord transfer output transfer_apply output_apply)
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {U : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g U} (L : CubeChart D C x)
    {mesh : ℕ → ℝ} {R : ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Lift.Local L.state.K R) (hr : R < 1/2)
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (δ : Differential A B) (z : A ⊗[ℝ] L.germ.Base)
    (hz : coefficient b.residue.toLinearMap z = 0)
    (hf : taylorValue b z L.germ.drift = 0)
    (G : L.ArcFamily hμ hcf hL hr c (δ.project.toLinearMap.rTensor _ z))
    {V : Local B P.menu.A}
    (hV : Ratio w a V (δ.dot.rTensor _ (L.arcInput b z)))
    (hflip : V = (tableSpin P.menu.flip).baseChange B V)
    (hG : ∀ d, V = (Cube.action.reading L.action.act d).baseChange B V)

include hz hf hV hflip hG

theorem arc_frame_fixed :
    transfer G 3 (output G 3 V) = ((n:ℝ)^3)⁻¹ • output G 3 V := by
  let u := levelProject hμ hcf B 3 ((G.marker 3).L V)
  let j := levelInclude hμ hcf B 3
  have hu : j u = (G.marker 3).L V :=
    L.arc_density_included hμ hcf hL hr b c δ z hz G hflip hG
  have hv : u = (n:B)^3 • G.pairTransfer u :=
    L.arc_density_fixed hμ hcf hL hr b c δ z hz hf G hV hflip
  let z₀ := δ.project.toLinearMap.rTensor _ z
  have hz₀ := L.projected_origin b c δ.project z hz
  obtain ⟨_,hc,hspin,hact⟩ := L.arc_admissible c z₀
  have hi := (G.arc_inclusion (L.arc_code c z₀ hz₀) hc L.spectral.odd L.action hspin hact).2
  have hh : j (G.pairTransfer u) = (G.marker 3).C (j u) := hi u
  have hw := congrArg j hv
  rw [map_smul,hh,hu] at hw
  apply (coord B hμ hcf 3).injective
  rw [transfer_apply,map_smul,output_apply,LinearEquiv.apply_symm_apply]
  have hp : 0 < (n:ℝ) := by exact_mod_cast L.spectral.odd.pos
  rw [eq_inv_smul_iff₀ (pow_ne_zero 3 hp.ne'),←algebraMap_smul B,map_pow,map_natCast]
  exact hw.symm

end UniqueCFT.Report.Radial.CubeChart
end
