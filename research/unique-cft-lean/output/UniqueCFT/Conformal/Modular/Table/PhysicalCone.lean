module

public import UniqueCFT.Conformal.Modular.Table.Physical
public import UniqueCFT.Conformal.Modular.Ray.Cone
public import UniqueCFT.Conformal.Modular.Inclusion.Cut

/-! Recover the full truncated cone from physical plateau probes.
Only the planar net supplies matrix approximations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Geometry.Wedge Geometry.RayCut Entropy.PulseWord.Algebra UniqueCFT.Modular.Inclusion
open Entropy.Pulse (planeNet)
open Entropy.Sweep (PlanarLocal)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} (K : Kinematics G) {R c : ℝ}

theorem physical_cone (v : Vacuum G.vacuum) (D : CutData K.system)
    (hm : PlanarLocal (planeNet G.net))
    (hR : 0 < R) (hreg : RightRegular (fun t => G.net.alg (tube 0 t t)) (2 * R))
    (hc : 0 < c) (hb : c ≤ R / 8)
    (hp : ∀ n, Nonempty (Physical K.system R (plateau c n))) :
    G.net.alg (tube (2 * R) (2 * R) (2 * R)) = G.net.cut (quad (2 * R)⁻¹) := by
  have d := flat_of_plane D K.realized G.cyclic hm
  exact Reverse.tube_eq_cone K (mul_pos zero_lt_two hR) (mul_pos zero_lt_two hR)
    (physical_vertical d D v K.realized hR hreg hc hb hp)

theorem physical_cone_of_plane (v : Vacuum G.vacuum)
    (T : Translation H) (hT : T.Covariant G.net.alg)
    (hplane : ∀ f, Roof f → GenericPlane G.net f)
    (hm : PlanarLocal (planeNet G.net))
    (hR : 0 < R) (hreg : RightRegular (fun t => G.net.alg (tube 0 t t)) (2 * R))
    (hc : 0 < c) (hb : c ≤ R / 8)
    (hp : ∀ n, Nonempty (Physical K.system R (plateau c n))) :
    G.net.alg (tube (2 * R) (2 * R) (2 * R)) = G.net.cut (quad (2 * R)⁻¹) :=
  physical_cone K v (K.cutData T hT hplane) hm hR hreg hc hb hp

end UniqueCFT.Modular.Table
end
