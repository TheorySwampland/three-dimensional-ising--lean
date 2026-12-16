module

public import UniqueCFT.Conformal.Modular.Inclusion.Profile
public import UniqueCFT.Entropy.Pulse.ThinMotion
public import UniqueCFT.Entropy.Pulse.TiltMotion
public import UniqueCFT.Geometry.Pulse.PlaneShift

/-!
# Horizontal placement and boost of a pair of shallow windows

The same unitary carries both windows and the entire exterior. The
horizontal position is arbitrary. The boost sends intrinsic depth
`s` to null height `s/r`.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge PulseWord.Algebra Set UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {r : ℝ}

theorem planeNet_above_zero (N : Net H) :
    planeNet N (above 0) = N.cut 0 := by
  change _ = N.alg (region (Geometry.Wedge.const 0))
  rw [planeNet_open _ (open_above _),develop_above_plane,region_const]

theorem weyl_develop_shift (x : ℝ) (A : Set ℂ) :
    weylMove x 0 '' develop ((fun z => z+(x : ℂ)) ⁻¹' A) = develop A := by
  rw [← shifted_develop]
  have ht (p : Point) : weylMove x 0 p = p + plane x := by
    ext <;> simp [weylMove,nullMove,plane]
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    rw [ht]
    exact hq
  · intro hp
    refine ⟨p - plane x,?_,?_⟩
    · simpa only [shifted,mem_ofPred_eq,sub_add_cancel] using hp
    · rw [ht,sub_add_cancel]

namespace ThinFrame

def motion (K : Kinematics G) (x r : ℝ) : Motion H :=
  boostAt G.vacuum (G.net.cut 0) r⁻¹ * K.weyl.op x 0

theorem fixed (K : Kinematics G) (x r : ℝ) : motion K x r G.vacuum = G.vacuum := by
  change boostAt _ _ _ (K.weyl.op x 0 G.vacuum) = _
  rw [K.vacuum_weyl,boostAt_eq G.base]
  exact UniqueCFT.Modular.unitary_vacuum G.base.1 G.base.2 _

theorem base (K : Kinematics G) (x : ℝ) (hr : 0 < r) :
    conjugate (motion K x r) (G.net.cut 0) = G.net.cut 0 := by
  change conjugate (K.system.modular.boost (K.system.net.cut 0) r⁻¹ *
    K.system.weyl.op x 0) (K.system.net.cut 0) = K.system.net.cut 0
  rw [conjugate_mul,K.system.horizontal,K.system.dilate (inv_pos.mpr hr),smul_zero]

theorem exterior (K : Kinematics G) (x : ℝ) (hr : 0 < r) :
    conjugate (motion K x r) (planeNet G.net (above 0)).commutant =
      (G.net.cut 0).commutant := by
  rw [planeNet_above_zero,← conjugate_commutant,base K x hr]

theorem window (K : Kinematics G) (x : ℝ) (hr : 0 < r) {A : Set ℂ} (ho : IsOpen A) :
    conjugate (motion K x r) (planeNet G.net ((fun z => z+(x:ℂ)) ⁻¹' A)) =
      chartNet G.net (tilt hr 0) A := by
  have hu : IsOpen ((fun z => z+(x:ℂ)) ⁻¹' A) := ho.preimage (by fun_prop)
  have he : boost r⁻¹ = tilt hr 0 := by
    funext p
    simp [boost,tilt_apply,div_eq_mul_inv,mul_comm]
  rw [motion,conjugate_mul,planeNet_open _ hu,K.weyl_image _ _ _ (isOpen_develop hu),
    weyl_develop_shift,K.boost_image _ (inv_pos.mpr hr) _ (isOpen_develop ho),he]
  rfl

end ThinFrame
end UniqueCFT.Entropy.Pulse
end
