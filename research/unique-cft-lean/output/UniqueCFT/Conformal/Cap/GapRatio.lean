module

public import UniqueCFT.Conformal.Sector.Four
public import UniqueCFT.Conformal.Modular.Inclusion.Profile
public import UniqueCFT.Geometry.Wedge.Envelope
public import UniqueCFT.Geometry.Wedge.Shear
import UniqueCFT.Analysis.Modular.Complement

/-! The ratios for a flat cut and a parabolic cut share a single
one-parameter group. Reflection reverses modular time and the group
parameter, with the two signs cancelling to first order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Geometry.Wedge Filter Set
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω ξ : H} {M N : VonNeumannAlgebra H} {G : Ground H} (K : Kinematics G)
    {f : Profile} {a t r : ℝ}

abbrev reflectedCut (G : Ground H) (f : Profile) :=
  G.net.alg (reflect ⁻¹' region f)

theorem boostAt_commutant (h : StandardAt M Ω) (r : ℝ) :
    boostAt Ω M.commutant r = boostAt Ω M r⁻¹ := by
  have k : StandardAt M.commutant Ω := ⟨h.2, by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact h.1⟩
  rw [boostAt_eq k,boostAt_eq h,Real.log_inv,standard_commutant h.1 h.2 k.2]
  exact LinearIsometryEquiv.ext (motion_complement (standard h.1 h.2) _)

theorem reflected_boost (hf : Allowed f) (hr : 0 < r) :
    boostAt G.vacuum (reflectedCut G f) r =
      K.system.flow f (r⁻¹-1) * boostAt G.vacuum (G.net.cut 0) r⁻¹ := by
  have he : reflectedCut G f =
      conjugate (K.system.flow f (-1)) (G.net.cut 0).commutant :=
    System.reflected_motion K.reflection hf
  have hu := K.system.path hf
  rw [he]
  refine ((canonical G.vacuum).covariant _ _ (hu.fix _) r hr).trans ?_
  change K.system.flow f (-1) * boostAt G.vacuum (G.net.cut 0).commutant r *
    (K.system.flow f (-1))⁻¹ = _
  have hc : boostAt G.vacuum (G.net.cut 0) r⁻¹ * K.system.flow f 1 =
      K.system.flow f (r⁻¹*1) * boostAt G.vacuum (G.net.cut 0) r⁻¹ :=
    hu.scale _ (inv_pos.mpr hr) _
  rw [boostAt_commutant G.base,Flow.neg,inv_inv,← Flow.neg,mul_assoc,hc,
    ← mul_assoc,← Flow.add,mul_one,neg_add_eq_sub]

theorem offset_flow (b : ℝ) (ha : 0 < a) (u : ℝ) :
    K.system.flow (const b + quad a) u =
      K.system.cone (a*u) * K.system.flow (const b) u := by
  have hf : Allowed (quad a) := Allowed.parabolic ha 0 0
  have he : conjugate (K.system.weyl.vertical.scale b 1) (K.system.net.cut (quad a)) =
      K.system.net.cut (const b + quad a) := by
    change conjugate (K.weyl.vertical (b*1)) (G.net.cut (quad a)) = G.net.cut _
    rw [mul_one,K.vertical_cut]
  have hp := K.system.flat_path b
  have hi := hp.compose (K.system.cone_path ha)
    (K.system.path ((Allowed.const b).add hf)) he u
  rw [hi,(K.system.path (Allowed.const b)).unique hp]
  exact (K.system.cone_vertical (a*u) (b*u)).symm.eq

theorem cap_ratio (b : ℝ) (ha : 0 < a) (hr : 0 < r) :
    boostAt G.vacuum (G.net.cut (const b + quad a)) r =
      K.system.cone (a * (1-r)) * boostAt G.vacuum (G.net.cut (const b)) r := by
  have hf : Allowed (quad a) := Allowed.parabolic ha 0 0
  change K.system.modular.boost (K.system.net.cut (const b + quad a)) r =
    _ * K.system.modular.boost (K.system.net.cut (const b)) r
  rw [(K.system.path ((Allowed.const b).add hf)).ratio hr,
    (K.system.path (Allowed.const b)).ratio hr,offset_flow K b ha,mul_assoc]

theorem reflected_cap_ratio (b : ℝ) (ha : 0 < a) (hr : 0 < r) :
    boostAt G.vacuum (reflectedCut G (const b + quad a)) r =
      K.system.cone (a * (r⁻¹-1)) * boostAt G.vacuum (reflectedCut G (const b)) r := by
  have hf : Allowed (quad a) := Allowed.parabolic ha 0 0
  rw [reflected_boost K ((Allowed.const b).add hf) hr,reflected_boost K (Allowed.const b) hr,
    offset_flow K b ha,mul_assoc]

end UniqueCFT.Entropy.Sector
end
