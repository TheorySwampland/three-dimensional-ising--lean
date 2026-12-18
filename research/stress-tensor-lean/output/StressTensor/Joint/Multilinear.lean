module

public import StressTensor.Joint.Replace

/-! Multilinearity comes from the actual lattice polynomials. This
avoids assuming any linearity or common pointwise versions of shell
representatives for uncountably many polarizations. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {k m : ℕ}

theorem product_update (g : Fin k → Tensor → ℝ) (A : Fin k → Tensor) (i : Fin k) (B : Tensor) :
    (∏ j, g j (Function.update A i B j)) =
      g i B * ∏ j ∈ Finset.univ.erase i, g j (A j) := by
  have h : (fun j => g j (Function.update A i B j)) =
      Function.update (fun j => g j (A j)) i (g i B) := by
    funext j
    by_cases he : j = i
    · subst j
      simp
    simp [he]
  rw [h, Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]

variable (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (a : ℝ) (u : Fin k → Site) (v : Fin m → Site) (A : Fin k → Tensor) (i : Fin k)

theorem lattice_add (B C : Tensor) :
    latticeMoment ν z ℓ a u v (Function.update A i (B + C)) =
      latticeMoment ν z ℓ a u v (Function.update A i B) +
      latticeMoment ν z ℓ a u v (Function.update A i C) := by
  simp only [latticeMoment]
  rw [← integral_add]
  · refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    let g (j : Fin k) (D : Tensor) := contract D (latticeTensor ℓ σ (u j)) / a ^ 3
    have he : g i (B + C) = g i B + g i C := by
      simp only [g, contract, Matrix.add_apply, add_mul, Finset.sum_add_distrib, add_div]
    let d := ∏ j, (z a : ℝ) * spinValue σ (v j)
    change (∏ j, g j (Function.update A i (B + C) j)) * d =
      (∏ j, g j (Function.update A i B j)) * d + (∏ j, g j (Function.update A i C j)) * d
    simp only [product_update g A i, he, add_mul]
  · apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    fun_prop
  · apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    fun_prop

theorem lattice_smul (c : ℝ) (B : Tensor) :
    latticeMoment ν z ℓ a u v (Function.update A i (c • B)) =
      c * latticeMoment ν z ℓ a u v (Function.update A i B) := by
  simp only [latticeMoment]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  let g (j : Fin k) (D : Tensor) := contract D (latticeTensor ℓ σ (u j)) / a ^ 3
  have he : g i (c • B) = c * g i B := by simp only [g, contract_smul_left, mul_div_assoc]
  let d := ∏ j, (z a : ℝ) * spinValue σ (v j)
  change (∏ j, g j (Function.update A i (c • B) j)) * d =
    c * ((∏ j, g j (Function.update A i B j)) * d)
  simp only [product_update g A i, he, mul_assoc]

/-- Every pointwise limit along any chosen site paths defines a
multilinear map. No uniformity in the polarization is needed. -/
theorem multilinear_of_limit {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {L : ℝ → ℝ × ℝ} {u : ℝ → Fin k → Site} {v : ℝ → Fin m → Site}
    {F : (Fin k → Tensor) → ℝ}
    (ht : ∀ A, Tendsto (fun b => latticeMoment ν z (L b⁻¹) b (u b) (v b) A)
      (𝓝[>] 0) (𝓝 (F A))) :
    ∃ M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => Tensor) ℝ, ∀ A, M A = F A := by
  refine ⟨MultilinearMap.mk' F ?_ ?_, fun _ => rfl⟩
  · intro A i B C
    exact tendsto_nhds_unique
      ((ht _).congr fun b => lattice_add ν z (L b⁻¹) b (u b) (v b) A i B C)
      ((ht _).add (ht _))
  · intro A i c B
    exact tendsto_nhds_unique
      ((ht _).congr fun b => lattice_smul ν z (L b⁻¹) b (u b) (v b) A i c B)
      ((ht _).const_mul c)

end StressTensor.Joint
end
