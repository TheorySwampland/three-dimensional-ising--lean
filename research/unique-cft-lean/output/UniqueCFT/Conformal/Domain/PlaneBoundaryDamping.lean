module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryCone
import OSReconstruction.GeneralResults.SchwartzDamping

/-! A Schwartz family representing positive heat on the cumulative
energy cone. At zero its chosen representative retains the cutoff,
which is harmless on the cone. This avoids a false assertion of
Schwartz convergence to the uncut test on negative energies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open Filter OSReconstruction
open QFTInfra.Foundation
open scoped Topology SchwartzMap

variable {m : ℕ}

def totalEnergy {m : ℕ} : Config 2 m →L[ℝ] ℝ where
  toFun := totalTail
  map_add' ξ η := by simp [totalTail, Finset.sum_add_distrib]
  map_smul' c ξ := by simp [totalTail, Finset.mul_sum]
  cont := by unfold totalTail; fun_prop

theorem totalEnergy_apply (ξ : Config 2 m) : totalEnergy ξ = totalTail ξ := rfl

theorem exists_damped (ψ : Test 2 m) :
    ∃ (q : ℝ → Test 2 m) (q₀ : Test 2 m),
      (∀ t : ℝ, 0 < t → ∀ ξ : Config 2 m, PositiveMomenta ξ →
        physics (q t) ξ = damping t (totalTail ξ) * physics ψ ξ) ∧
      (∀ ξ : Config 2 m, PositiveMomenta ξ → physics q₀ ξ = physics ψ ξ) ∧
      Tendsto q (𝓝[>] 0) (𝓝 q₀) := by
  let A := flattenCLEquivReal m 3
  let L : (Fin (m*3) → ℝ) →L[ℝ] ℝ := totalEnergy.comp A.symm.toContinuousLinearMap
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm (physics ψ)
  let K := SchwartzMap.smulLeftCLM ℂ
    ((fun r : ℝ => (SCV.smoothCutoff r : ℂ)) ∘ L) g
  have hK (ξ : Fin (m*3) → ℝ) :
      K ξ = (SCV.smoothCutoff (L ξ) : ℂ) * physics ψ (A.symm ξ) := by
    unfold K
    rw [SchwartzMap.smulLeftCLM_apply_apply
      (SCV.smoothCutoff_complex_hasTemperateGrowth.comp L.hasTemperateGrowth)]
    rfl
  have hs : ∃ M : ℝ, ∀ ξ, ξ ∈ Function.support (⇑K) → -M ≤ L ξ := by
    refine ⟨1,fun ξ hξ => ?_⟩
    by_contra! h
    apply hξ
    rw [hK, SCV.smoothCutoff_zero_of_le_neg_one h.le, Complex.ofReal_zero, zero_mul]
  obtain ⟨r,hr,ht⟩ := schwartz_exp_damping_tendsto K L hs
  let J : 𝓢(Fin (m*3) → ℝ, ℂ) →L[ℂ] Test 2 m :=
    inversePhysics.comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A)
  have hJ (f : 𝓢(Fin (m*3) → ℝ, ℂ)) (ξ : Config 2 m) :
      physics (J f) ξ = f (A ξ) := by
    unfold J
    rw [ContinuousLinearMap.comp_apply, physics_inversePhysics]
    rfl
  have hL (ξ : Config 2 m) : L (A ξ) = totalTail ξ := by
    change totalEnergy (A.symm (A ξ)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, totalEnergy_apply]
  have hk (ξ : Config 2 m) (hξ : PositiveMomenta ξ) : K (A ξ) = physics ψ ξ := by
    rw [hK, hL, SCV.smoothCutoff_one_of_nonneg hξ.total, Complex.ofReal_one,
      one_mul, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨J ∘ r, J K, ?_, fun ξ hξ => (hJ K ξ).trans (hk ξ hξ), (J.continuous.tendsto _).comp ht⟩
  intro t hpos ξ hξ
  rw [Function.comp_apply, hJ, hr t hpos, hL, hk ξ hξ, damping, neg_mul]

end UniqueCFT.GNS.Spectrum.Wick
end
