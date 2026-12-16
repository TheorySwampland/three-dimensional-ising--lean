module

public import UniqueCFT.Lattice.Report.Polymer.Real
public import UniqueCFT.Lattice.Report.Polymer.Change

/-! Real and imaginary parts are contractive linear projections.
Together with the inclusion these give the complexification of the
closed real form. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.RealSpace

open QFTModel.Ising3D
open scoped Classical

variable {A : Type} {r : ℝ} [Fact (1 < r)]

theorem real_controlled (z : Space A r) :
    Controlled r (fun x => ((Space.read r x z).re : ℂ)) ‖z‖ :=
  z.self.change (Complex.ofRealCLM.comp Complex.reCLM)
    (fun x => by
      change ‖(x.re : ℂ)‖ ≤ ‖x‖
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _)

def re : Space A r →L[ℝ] RealSpace A r :=
  LinearMap.mkContinuous
    ({ toFun := fun z : Space A r => (real_controlled z).realLift
       map_add' := by
         intro z v
         apply ext
         intro x
         rw [Controlled.read_realLift,map_add,map_add,Controlled.read_realLift,
           Controlled.read_realLift,Complex.add_re]
       map_smul' := by
         intro c z
         apply ext
         intro x
         rw [RingHom.id_apply,Controlled.read_realLift,(read r x).map_smul c _,Controlled.read_realLift,
           show Space.read r x (c • z) = c • Space.read r x z from
             ((Space.read r x).restrictScalars ℝ).map_smul c z,Complex.smul_re] } :
      Space A r →ₗ[ℝ] RealSpace A r)
    1 (fun z => by rw [one_mul]; exact (real_controlled z).norm_realLift)

theorem norm_re_le (z : Space A r) : ‖re z‖ ≤ ‖z‖ := (real_controlled z).norm_realLift

@[simp] theorem read_re (z : Space A r) (x : Site → A) :
    read r x (re z) = (Space.read r x z).re := rfl

@[simp] theorem re_embed (z : RealSpace A r) : re (embed z) = z := by
  apply ext
  intro x
  exact (read_eq z x).symm

@[simp] theorem re_I_embed (z : RealSpace A r) : re (Complex.I • embed z) = 0 := by
  apply ext
  intro x
  rw [read_re,map_smul,map_zero,smul_eq_mul,Complex.mul_re,Complex.I_re,Complex.I_im,
    im_embed,mul_zero,zero_mul,sub_zero]

theorem decompose (z : Space A r) :
    embed (re z) - Complex.I • embed (re (Complex.I • z)) = z := by
  apply Space.ext
  intro x
  rw [map_sub,map_smul,← coe_read,← coe_read,read_re,read_re,map_smul,smul_eq_mul,smul_eq_mul]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

end UniqueCFT.Report.Polymer.RealSpace
end
