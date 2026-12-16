module

public import UniqueCFT.Conformal.Spectrum.CompletedGround
public import UniqueCFT.Conformal.Spectrum.Dilation

/-! A unitary giving the scaling formula on real words also acts
geometrically on the additive completion. This implication needs no
prior scale law for the Euclidean random field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open UniqueCFT.Geometry QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Modular.Bisognano

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ s : ℝ}

theorem Edge.Relabel.scale {V : Wedge.Motion (space R)} (hV : Edge.Relabel R V (Edge.scaleLetter Δ s))
    (S : Set Wedge.Point) : Wedge.conjugate V (Edge.localAlg R (Diamond.nullFrame ⁻¹' S)) =
      Edge.localAlg R (Diamond.nullFrame ⁻¹' ((fun p => Real.exp s • p) '' S)) := by
  have he : Wedge.conjugate V (Edge.localAlg R (Diamond.nullFrame ⁻¹' S)) =
      Edge.localAlg R ((fun x => Real.exp s • x) '' (Diamond.nullFrame ⁻¹' S)) :=
    hV.localAlg (fun f => Edge.supported_scaleTest Δ s _ f)
  rw [he]
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨Diamond.nullFrame y,hy,(map_smul Diamond.nullFrame _ _).symm⟩
  · rintro ⟨y,hy,he⟩
    refine ⟨Diamond.nullFrame.symm y,by simpa only [Set.mem_preimage,
      ContinuousLinearEquiv.apply_symm_apply] using hy,Diamond.nullFrame.injective ?_⟩
    rwa [map_smul,ContinuousLinearEquiv.apply_symm_apply]

theorem Completion.scale (V : Wedge.Motion (space R)) (hV : Edge.Relabel R V (Edge.scaleLetter Δ s))
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)
    (S : Set Wedge.Point) : Wedge.conjugate V ((completedGround hμ hR).net.alg S) =
      (completedGround hμ hR).net.alg ((fun p => Real.exp s • p) '' S) := by
  let e : Wedge.Point ≃L[ℝ] Wedge.Point :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.exp s) (Real.exp_pos _).ne')
  refine Completion.conjugate_net (N := (ground hμ hR).net) (e := e.toHomeomorph)
    (u := V) ?_ (fun T _ => hV.scale T) S
  intro x y
  change Wedge.spacelike x y ↔ Wedge.spacelike (Real.exp s • x) (Real.exp s • y)
  simp only [Wedge.spacelike,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← mul_sub]
  rw [show Real.exp s * (x.1-y.1) * (Real.exp s * (x.2.2-y.2.2)) +
      (Real.exp s * (x.2.1-y.2.1))^2 = Real.exp s ^ 2 *
        ((x.1-y.1)*(x.2.2-y.2.2)+(x.2.1-y.2.1)^2) by ring,
    mul_pos_iff_of_pos_left (sq_pos_of_pos (Real.exp_pos s))]

end UniqueCFT.GNS.Spectrum
end
