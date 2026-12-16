module

public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics
public import UniqueCFT.Geometry.Sector.Strong

/-! Strong continuity of null rotations follows from the conjugation
law for ordinary boosts and the strong continuity of their modular flow. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Geometry.Wedge Filter
open scoped InnerProductSpace Topology Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω ξ : H} {M N P Q : VonNeumannAlgebra H} {G : Ground H} {F F' : Profile}

theorem rotation_limit (K : Kinematics G) :
    StrongLimit (fun t : ℝ => K.weyl.op 0 t) (𝓝 0) 1 := by
  let B (t : ℝ) := boostAt G.vacuum (G.net.cut 0) (1+t)
  let U := K.weyl.op 0 1
  have hb : StrongLimit B (𝓝 0) 1 := by
    have hh : Tendsto (fun t : ℝ => Real.log (1+t)) (𝓝 0) (𝓝 0) := by
      simpa only [Pi.add_apply,id_eq,add_zero,Real.log_one] using!
        ((continuous_const (y := (1 : ℝ))).add continuous_id).continuousAt
          (x := (0 : ℝ)) |>.tendsto |>.log (by norm_num)
    intro x
    have ht := ((motion_continuous (standard G.base.1 G.base.2) x).tendsto 0).comp hh
    rw [motion_zero] at ht
    simp only [B,boostAt_eq G.base]
    exact ht
  have hu : StrongLimit (fun _ : ℝ => U) (𝓝 0) U := fun _ => tendsto_const_nhds
  have hw := ((hb.mul hu).mul hb.inv).mul hu.inv
  rw [one_mul,inv_one,mul_one,mul_inv_cancel] at hw
  intro x
  apply (hw x).congr'
  filter_upwards [lt_mem_nhds (show (-1 : ℝ)<0 by norm_num)] with t ht
  have hp : 0 < 1+t := by linarith
  have he : B t * U * (B t)⁻¹ * U⁻¹ = K.weyl.op 0 t := by
    unfold B U
    rw [K.boost_weyl _ hp,mul_one,mul_inv_cancel_right,K.weyl.inv,K.weyl.product]
    simp
  exact DFunLike.congr_fun he x

end UniqueCFT.Entropy.Sector
end
