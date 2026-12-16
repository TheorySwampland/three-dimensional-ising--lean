module

public import UniqueCFT.Analysis.Rigidity.Profile.Late
public import UniqueCFT.Analysis.Rigidity.Profile.RadialHigh
import Mathlib.Tactic.Positivity

/-! A single late difference works for every pair of vectors in the
unit balls. The exponent from combining scalar tests is absorbed by
raising the requested order of radial decay. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

set_option synthInstance.maxSize 4096

variable {ι V W Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {G : Grid ι → V →L[ℝ] W →L[ℝ] Z}

theorem slot_high (h : ∀ v w (l : Z →ₗ[ℝ] ℝ), High (fun z => l (G z v w))) :
    High (V := V →L[ℝ] W →L[ℝ] Z) G := by
  have ht : Late (V := V →L[ℝ] W →L[ℝ] Z)
      (fun (t : ℕ × ι) z => extent z ^ t.1)
      (fun t n => diff (List.replicate n t.2) G) := by
    apply Late.of_apply (V := V) (W := W →L[ℝ] Z)
    intro v
    apply Late.of_apply (V := W) (W := Z)
    intro w
    apply Late.of_dual
    intro l
    refine ⟨0,fun t => ?_⟩
    obtain ⟨N,hN⟩ := (h v w l).stage t.1 t.2
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨K,hK,hk⟩ := hN n hn
    exact ⟨K,hK,fun z => by simp only [pow_zero,mul_one,slot_diff]; exact hk z⟩
  obtain ⟨Q,hQ⟩ := ht
  intro d i
  obtain ⟨N,hN⟩ := hQ (d+Q,i)
  obtain ⟨K,hK,hk⟩ := hN N le_rfl
  refine ⟨N,K,hK,fun z => ?_⟩
  apply le_of_mul_le_mul_right _ (pow_pos (extent_pos z) Q)
  rw [mul_right_comm,←pow_add]
  exact hk z

end UniqueCFT.Rigidity.Profile
end
