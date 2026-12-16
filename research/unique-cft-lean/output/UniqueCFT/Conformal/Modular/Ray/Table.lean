module

public import UniqueCFT.Conformal.Modular.Ray.Cone
public import UniqueCFT.Conformal.Modular.Table.Complement

/-!
# The physical table criterion for removing a null ray

After the plane and kinematic input, the remaining assumptions concern
finite approximations, vanishing gains and the unmodified geometric
corner. No modular ratio or positive-energy continuation is supplied
for the perturbed corner.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Reverse

open Geometry.Wedge Geometry.RayCut UniqueCFT.Modular.Inclusion
open Entropy.PulseWord.Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} (K : Kinematics G) {a b c : ℝ}

def tubeFlow (G : Ground E) (ha : 0 < a) (hb : 0 < b) : Flow (Motion E) :=
  let k := standard_tube G ha hb
  Table.boostFlow k.1 k.2

theorem of_tables (v : Vacuum G.vacuum) (D : CutData K.system)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hF : ∀ n, Nonempty (Table.Family K.system (tubeFlow G ha hb) (plateau c n))) :
    G.net.alg (tube a a b) = G.net.cut (quad a⁻¹) := by
  have h := standard_tube G ha hb
  exact tube_eq_cone K ha hb (Table.vertical v K.realized D hc
    (Table.boostFlow_continuous h.1 h.2) hF)

theorem of_plane_and_tables (v : Vacuum G.vacuum) (T : Translation E)
    (hT : T.Covariant G.net.alg) (hp : ∀ f, Roof f → GenericPlane G.net f)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hF : ∀ n, Nonempty (Table.Family K.system (tubeFlow G ha hb) (plateau c n))) :
    G.net.alg (tube a a b) = G.net.cut (quad a⁻¹) :=
  of_tables K v (K.cutData T hT hp) ha hb hc hF

end UniqueCFT.Modular.Reverse
end
