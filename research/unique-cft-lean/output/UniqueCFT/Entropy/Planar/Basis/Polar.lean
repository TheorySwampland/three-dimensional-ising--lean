module

public import UniqueCFT.Entropy.Planar.Basis.PolarRange

/-! The polar phase of an element of a von Neumann algebra lies in the
same algebra. Every operator in the commutant intertwines the phase on
the range of the modulus and preserves the kernel. These two facts
suffice by continuity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Polar

variable (a : Op H)

/-- The initial projection is the support of the modulus. -/
theorem star_phase_mul_phase :
    star (phase a) * phase a = (initial a).starProjection := by
  apply ContinuousLinearMap.ext
  intro x
  have he := DFunLike.congr_fun (isometry a).adjoint_comp_self
    ((initial a).orthogonalProjectionOnto x)
  rw [comp_apply, one_apply_eq_self] at he
  rw [mul_apply_eq_comp, phase, star_eq_adjoint, adjoint_comp,
    Submodule.adjoint_orthogonalProjectionOnto, comp_apply, comp_apply, he]
  rfl

theorem phase_partial : phase a * star (phase a) * phase a = phase a := by
  rw [mul_assoc, star_phase_mul_phase]
  exact ContinuousLinearMap.ext fun x => phase_initial a ((initial a).orthogonalProjectionOnto x)

/-- Equality on the range of the modulus and on the kernel determines
a bounded map everywhere. -/
theorem ext_of_modulus {f g : Op H}
    (hm : f * CFC.abs a = g * CFC.abs a) (hk : ∀ x, a x = 0 → f x = g x) : f = g := by
  have he (y : initial a) : f y = g y := by
    refine (dense_modulus a).induction_on y
      (isClosed_eq (f.continuous.comp continuous_subtypeVal)
        (g.continuous.comp continuous_subtypeVal)) ?_
    exact fun x => DFunLike.congr_fun hm x
  apply ContinuousLinearMap.ext
  intro x
  have hz : a (x - (initial a).starProjection x) = 0 := by
    rw [← phase_zero_iff a, phase, comp_apply,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (Submodule.sub_starProjection_mem_orthogonal x), map_zero]
  have hu := hk _ hz
  rw [map_sub, map_sub, Submodule.starProjection_apply, he] at hu
  exact sub_left_inj.mp hu

/-- The final space has the same orthogonal complement as the range of
the original map. -/
theorem mul_phase_eq_zero_iff (b : Op H) : b * phase a = 0 ↔ b * a = 0 := by
  constructor
  · intro h
    calc
      b * a = b * (phase a * CFC.abs a) := by rw [phase_mul_abs]
      _ = 0 := by rw [← mul_assoc, h, zero_mul]
  · intro h
    apply ext_of_modulus a
    · rw [mul_assoc, phase_mul_abs, h, zero_mul]
    · intro x hx
      rw [mul_apply_eq_comp, (phase_zero_iff a x).mpr hx, map_zero, zero_apply]

theorem commute {b : Op H} (hab : Commute a b) (hab' : Commute a (star b)) :
    Commute (phase a) b := by
  apply ext_of_modulus a
  · rw [mul_assoc, (hab.cfcAbs_right hab').eq, ← mul_assoc, phase_mul_abs, hab.eq,
      mul_assoc, phase_mul_abs]
  · intro x hx
    have he : a (b x) = 0 := by
      rw [← mul_apply_eq_comp, hab.eq, mul_apply_eq_comp, hx, map_zero]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, (phase_zero_iff a _).mpr hx,
      (phase_zero_iff a _).mpr he, map_zero]

variable {a} {S : VonNeumannAlgebra H}

theorem phase_mem (ha : a ∈ S) : phase a ∈ S := by
  rw [← S.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro b hb
  exact (commute a (VonNeumannAlgebra.mem_commutant_iff.mp hb _ ha)
    (VonNeumannAlgebra.mem_commutant_iff.mp (star_mem hb) _ ha)).symm.eq

end Polar

/-- The phase, characterized by its initial kernel and final support. -/
theorem exists_polar {S : VonNeumannAlgebra H} {a : Op H} (ha : a ∈ S) :
    ∃ v : Op H, v ∈ S ∧ v * star v * v = v ∧ (∀ x, v x = 0 ↔ a x = 0) ∧
      (∀ b : Op H, b * v = 0 ↔ b * a = 0) :=
  ⟨Polar.phase a, Polar.phase_mem ha, Polar.phase_partial a,
    Polar.phase_zero_iff a, Polar.mul_phase_eq_zero_iff a⟩

end UniqueCFT.Entropy.Planar
end
