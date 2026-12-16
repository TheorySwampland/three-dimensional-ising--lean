module

public import UniqueCFT.Analysis.Modular.Generation.Motion
public import UniqueCFT.Conformal.Pressure.Orbit.DiagonalGraph

/-! Projection of the modular orbit to the vacuum diagonal. All
identities hold without faithfulness or normalization of the state
occupying the other diagonal entry. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Orbit

open UniqueCFT.Modular
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H}
    (h : UniqueCFT.Modular.Cyclic M Ω) (h' : UniqueCFT.Modular.Cyclic M.commutant Ω)

theorem project_transform (ψ : H) (v : K M Ω ψ) :
    project M Ω ψ 0 0 (transform (S M Ω ψ) v) =
      transform (standard h h') (project M Ω ψ 0 0 v) :=
  (transform_of_graph_pair _ _ _ _ (project_graph h h' ψ) (adjoint_project_graph h h' ψ) v).1.symm

theorem project_polar (ψ : H) (v : K M Ω ψ) :
    project M Ω ψ 0 0 (polar (S M Ω ψ) v) =
      polar (standard h h') (project M Ω ψ 0 0 v) :=
  (polar_of_graph_pair _ _ _ _ (project_graph h h' ψ) (adjoint_project_graph h h' ψ) v).symm

theorem project_motion (ψ : H) (t : ℝ) (v : K M Ω ψ) :
    project M Ω ψ 0 0 (motion (S M Ω ψ) t v) =
      motion (standard h h') t (project M Ω ψ 0 0 v) :=
  motion_of_graph_pair _ _ _ _ (project_graph h h' ψ) (adjoint_project_graph h h' ψ) t v

end UniqueCFT.Entropy.Pressure.Orbit
end
