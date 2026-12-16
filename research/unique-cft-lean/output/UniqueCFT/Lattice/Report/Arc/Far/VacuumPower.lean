module

public import UniqueCFT.Lattice.Report.Arc.Far.Beyond
public import UniqueCFT.Lattice.Report.Arc.Susceptibility
public import UniqueCFT.Lattice.Report.Profile.Power
public import UniqueCFT.Lattice.Report.Profile.Mark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The vacuum output has no amplification. Pairing any level above
one with a level at least three gives a strict fourth power estimate,
hence a margin above the threshold for spatial summation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Rigidity.Profile
open scoped TensorProduct Classical

theorem vacuum_power (n p : ℕ) :
    PowerEstimate n p 0 (ContinuousLinearEquiv.refl ℝ ℝ) := by
  refine ⟨1,zero_lt_one,fun k => ?_⟩
  have hh := one_le_pow₀ (n := p) (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) k))
  have he : (ContinuousLinearEquiv.refl ℝ ℝ).toContinuousLinearMap = 1 := rfl
  simp only [show (ContinuousLinearEquiv.refl ℝ ℝ).symm = ContinuousLinearEquiv.refl ℝ ℝ from rfl,
    he,one_pow,norm_one,mul_zero,Real.exp_zero,inv_one,one_mul,mul_one]
  exact ⟨hh,hh⟩

variable {B Y V W : Type} [CommRing B] [Algebra ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {A : V ≃L[ℝ] V} {E : W ≃L[ℝ] W} {a e : ℝ} {n p : ℕ}
    {ℓ : Local B Y →ₗ[B] B} {J : V →ₗ[ℝ] Local B Y} {U : W →ₗ[ℝ] Local B Y}

set_option synthInstance.maxSize 4096

theorem vacuum_beyond (l : B →ₗ[ℝ] ℝ) (ha : 1 < a) (he : 3 ≤ e)
    (hA : PowerEstimate n p a A) (hE : PowerEstimate n p e E)
    (h : Scheme n (Rigidity.Profile.radial (Fin 3)) (coupling A E (ContinuousLinearEquiv.refl ℝ ℝ))
      (Profile.table (meanToMark ℓ) (markToMean l) J U)) (x : V) (y : W) :
    Beyond 3 (fun z : Site => l (ℓ (prod B Y (J x) (shiftA B Y z (U y))))) := by
  let P : (V →L[ℝ] W →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ y).comp (ContinuousLinearMap.apply ℝ (W →L[ℝ] ℝ) x)
  obtain ⟨K,hK,hk⟩ := Profile.far h hA hE (vacuum_power n p)
    (s := 4) (by norm_num) (by linarith) P
  refine ⟨4,by norm_num,K,hK,fun z hz => ?_⟩
  have hh := hk z hz
  change ‖Profile.table (meanToMark ℓ) (markToMean l) J U z x y‖ ≤ _ at hh
  rwa [Profile.table_apply,markToMean_apply] at hh

end UniqueCFT.Report.Arc.Far
end
