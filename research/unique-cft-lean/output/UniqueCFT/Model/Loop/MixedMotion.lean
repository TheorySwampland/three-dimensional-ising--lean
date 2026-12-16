module

public import UniqueCFT.Model.Loop.Mixed
public import UniqueCFT.Lattice.Planar.Mixed.Scale

/-! Common transport of the physical magnetic net and its diagonal
under translations, rotations, and scale changes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Geometry.Wedge Entropy Entropy.Planar Entropy.Pulse Spectrum Coupling Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {Δ r : ℝ} {U V : Set ℂ}
    {u : Motion (Space globalGerm μ.toMeasure)}

theorem plane_move (D : Records μ) (hu : IsOpen U) (hv : IsOpen V)
    (he : D.net V = conjugate u (D.net U)) :
    planeNet (completedGround hμ hR).net V = conjugate (moveUnitary (Wick.orientedPlane hμ hR) u)
      (planeNet (completedGround hμ hR).net U) := by
  rw [reconstructed_plane hμ hR,physicalPlane_eq hμ hR D,Function.comp_apply,
    Function.comp_apply,D.openNet_eq hu,D.openNet_eq hv,he,represent_conjugate]

theorem diagonal_move (he : Planar.diagonal μ V = conjugate u (Planar.diagonal μ U)) :
    diagonal hμ hR V = conjugate (moveUnitary (Wick.orientedPlane hμ hR) u)
      (diagonal hμ hR U) := by
  rw [diagonal,diagonal,he,represent_conjugate]

theorem vacuum_move (he : u (Planar.vacuum globalGerm μ.toMeasure) =
    Planar.vacuum globalGerm μ.toMeasure) :
    moveUnitary (Wick.orientedPlane hμ hR) u (vacuum R) = vacuum R := by
  let e := Wick.orientedPlane hμ hR
  rw [← Wick.orientedPlane_vacuum hμ hR]
  change e (u (e.symm (e _))) = e _
  rw [e.symm_apply_apply,he]

theorem mixed_similarity (hs : IsScaleCovariant μ Δ) (b : Circle) (v : ℂ) (hr : 0 < r) :
    ∃ u : Motion (space R), u (vacuum R) = vacuum R ∧ ∀ U : Set ℂ,
      (IsOpen U → planeNet (completedGround hμ hR).net
        ((fun z => rotation b (r • z) - v) ⁻¹' U) =
          conjugate u (planeNet (completedGround hμ hR).net U)) ∧
      diagonal hμ hR ((fun z => rotation b (r • z) - v) ⁻¹' U) =
        conjugate u (diagonal hμ hR U) := by
  let D := canonical (ν := ν) hμ
  obtain ⟨u,hu,hA,hB⟩ := (D.mixedAction_rigid hμ b v).comp (D.mixedAction_scale hμ hs hr)
  have hc : Continuous (fun z : ℂ => rotation b (r • z) - v) :=
    ((rotation b).continuous.comp (continuous_const_smul r)).sub (continuous_const (y := v))
  exact ⟨_,vacuum_move hμ hR hu,fun U =>
    ⟨fun ho => plane_move hμ hR D ho (ho.preimage hc) (hA U),diagonal_move hμ hR (hB U)⟩⟩

end UniqueCFT.GNS
end
