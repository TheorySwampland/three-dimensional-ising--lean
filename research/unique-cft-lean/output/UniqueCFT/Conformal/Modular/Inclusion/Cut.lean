module

public import UniqueCFT.Conformal.Modular.Inclusion.Profile

/-!
# Null cuts from ordinary wedge data and planar duality

Only a common vacuum, the usual kinematic symmetries and duality of
shallow polygonal cuts remain. No analytic half-sided theorem or
profile flow is required from the caller.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion.Kinematics

open Geometry.Wedge Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} (K : Kinematics G)

theorem realized : Realized K.system.modular (K.system.net.cut 0) := G.base.realized

theorem strong : K.system.Strong where
  vertical := by
    have he := G.base.realized.flow (K.vertical_path 1)
    intro x
    have hh := (he x).tendsto (0 : ℝ)
    simpa only [Flow.scale, one_mul, Flow.zero] using! hh
  cone := by
    have he := K.realized.flow (K.system.path (Allowed.parabolic one_pos 0 0))
    intro x
    have hh := (he x).tendsto (0 : ℝ)
    rw [Flow.zero] at hh
    exact hh

def cutData (T : Translation E) (hT : T.Covariant G.net.alg)
    (hp : ∀ f, Roof f → GenericPlane G.net f) : CutData K.system where
  reflection := K.reflection
  strong := K.strong
  translation := T
  covariant := hT
  locality := G.locality
  plane := hp

include K in
theorem dual (T : Translation E) (hT : T.Covariant G.net.alg)
    (hp : ∀ f, Roof f → GenericPlane G.net f)
    {f : Profile} (hf : Continuous f) (hu : Subquadratic f) :
    (G.net.cut f).commutant = G.net.alg (opposite f) :=
  (K.cutData T hT hp).dual hf hu

theorem transport (T : Translation E) (hT : T.Covariant G.net.alg)
    (hp : ∀ f, Roof f → GenericPlane G.net f)
    {f : Profile} {C : ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ C)
    (t : ℝ) (g : Profile) :
    conjugate (K.profile f t) (G.net.cut g) = G.net.cut (t • f + g) :=
  (K.cutData T hT hp).transport hf hb t g

end UniqueCFT.Modular.Inclusion.Kinematics
end
