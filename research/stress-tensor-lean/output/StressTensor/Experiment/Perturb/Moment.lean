module

public import StressTensor.Experiment.Perturb.Envelope

/-! Mixed moments with independently translated slots. A single variable
slot is compared against its fixed majorant, while other slots may
already have been translated. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment.Perturb

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Ward (compare_moment moment_update_smul moment_update_add_smul rescaled_integrable)
open scoped Topology

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {m : ℕ} {f : Fin m → RealTest} {d : ℝ → Fin m → Point 2}

theorem shifted_moment (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hf : IsCompactFamily f) (hd : ∀ i, Tendsto (fun a => d a i) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun a => mixedMoment (rescaledFieldLaw ν a (z a))
      (fun i => shift (d a i) (f i))) (𝓝[>] 0) (𝓝 (mixedMoment μ f)) := by
  choose χ hχ using fun i => envelope (hf i)
  let F (s : Finset (Fin m)) (a : ℝ) (j : Fin m) : RealTest :=
    if j ∈ s then shift (d a j) (f j) else f j
  have hb : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i, ‖d a i‖ ≤ 1 := by
    exact eventually_all.mpr fun i => (hd i).norm.eventually_le_const (by simp)
  have aux (s : Finset (Fin m)) :
      Tendsto (fun a => mixedMoment (rescaledFieldLaw ν a (z a)) (F s a))
        (𝓝[>] 0) (𝓝 (mixedMoment μ f)) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [F, Finset.notMem_empty, ite_false, id_eq] using (hl.2 m f).2.2
    | @insert i s hi ih =>
      let e (a : ℝ) := shift (d a i) (f i) - f i
      have hu : Tendsto (fun a => mixedMoment (rescaledFieldLaw ν a (z a))
          (Function.update (F s a) i (e a))) (𝓝[>] 0) (𝓝 0) := by
        have ht := (hd i).norm.mul (hl.2 m χ).2.2
        rw [norm_zero, zero_mul] at ht
        rw [tendsto_iff_norm_sub_tendsto_zero]
        simp only [sub_zero]
        refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
        filter_upwards [self_mem_nhdsWithin, hb] with a ha h
        have he := moment_update_smul (rescaledFieldLaw ν a (z a)) χ i (χ i) ‖d a i‖
        rw [Function.update_eq_self] at he
        rw [Real.norm_eq_abs, id_eq, ← he]
        apply compare_moment ν ha
        intro j x
        by_cases hj : j = i
        · subst j
          rw [Function.update_self, Function.update_self, smul_apply, smul_eq_mul]
          exact (hχ i _ (h i) x).2.2
        rw [Function.update_of_ne hj, Function.update_of_ne hj]
        unfold F
        split
        · exact (hχ j _ (h j) x).1
        · exact (hχ j _ (h j) x).2.1
      have ht := ih.add hu
      rw [add_zero] at ht
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a ha
      have he : Function.update (F s a) i (f i) = F s a := by
        rw [show f i = F s a i by simp [F, hi], Function.update_eq_self]
      have he' : Function.update (F s a) i (shift (d a i) (f i)) = F (insert i s) a := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [F]
        simp [F, hj]
      have ht' := moment_update_add_smul (rescaled_integrable ν ha (z a)) (F s a) i (f i) (e a) 1
      rwa [one_smul, show f i + e a = shift (d a i) (f i) from add_sub_cancel _ _,
        he', he, one_mul, eq_comm] at ht'
  simpa only [F, Finset.mem_univ, ite_true] using aux Finset.univ

end StressTensor.Experiment.Perturb
end
