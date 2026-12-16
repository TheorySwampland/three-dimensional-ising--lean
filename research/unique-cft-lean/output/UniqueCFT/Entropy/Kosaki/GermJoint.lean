module

public import UniqueCFT.Entropy.Kosaki.ProductNull
public import UniqueCFT.Entropy.Kosaki.ProductSigma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Interchange of two descending families with their join under
equivalence of the separated joint and product laws. The bounded
arctangent is used only for transport of representatives between
laws that agree on null events. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Set Filter MeasureTheory Submodule

variable {Ω : Type*} {M L : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

omit mΩ in
private theorem diag_comap (M L : MeasurableSpace Ω) :
    (M.prod L).comap (fun ω : Ω => (ω, ω)) = M ⊔ L := by
  simpa only [MeasurableSpace.comap_id, id_eq] using
    (MeasurableSpace.comap_prodMk (mβ := M) (mγ := L) (id : Ω → Ω) id)

omit [IsProbabilityMeasure μ] in
private theorem diag_rep {f : Ω → ℝ} (h : AEStronglyMeasurable[M ⊔ L] f μ) :
    ∃ g : Ω × Ω → ℝ, Measurable[M.prod L] g ∧ f =ᵐ[μ] fun ω => g (ω, ω) := by
  obtain ⟨F, hF, he⟩ := h
  have hF' := hF.measurable
  rw [← diag_comap] at hF'
  obtain ⟨g, hg, rfl⟩ := Measurable.exists_eq_measurable_comp (mY := M.prod L)
    (f := fun ω : Ω => (ω, ω)) hF'
  exact ⟨g, hg, he⟩

omit [IsProbabilityMeasure μ] in
private theorem diag_ae (h : EquivalentPair μ M L) {f g : Ω × Ω → ℝ}
    (hf : Measurable[M.prod L] f) (hg : Measurable[M.prod L] g) :
    f =ᵐ[μ.prod μ] g ↔ (fun ω => f (ω, ω)) =ᵐ[μ] fun ω => g (ω, ω) := by
  rw [EventuallyEq, EventuallyEq, ae_iff, ae_iff]
  exact h {x | ¬ f x = g x} (measurableSet_eq_fun hf hg).compl

omit mΩ in
private theorem pair_rep {f : Ω × Ω → ℝ}
    (h : Measurable[M.prod L] f) :
    Measurable[M ⊔ L] (fun ω => f (ω, ω)) := by
  rw [← diag_comap]
  exact h.comp (Measurable.of_comap_le le_rfl)

variable {m l : ℕ → MeasurableSpace Ω}

private theorem joint_le (hm : ∀ k, m k ≤ mΩ) (hl : ∀ k, l k ≤ mΩ)
    (h : Antitone m) (g : Antitone l) (he : EquivalentPair μ (m 0) (l 0)) :
    (⨅ k, lpMeas ℝ ℝ (m k ⊔ l k) 2 μ) ≤ lpMeas ℝ ℝ ((⨅ k, m k) ⊔ (⨅ k, l k)) 2 μ := by
  intro u hu
  choose F hF hdiag using fun k => diag_rep (M := m k) (L := l k)
    (mem_lpMeas_iff_aestronglyMeasurable.mp ((Submodule.mem_iInf _).mp hu k))
  let v (z : Ω × Ω) := Real.arctan (F 0 z)
  have hv : Measurable[(m 0).prod (l 0)] v :=
    Real.continuous_arctan.measurable.comp (hF 0)
  have hmem : MemLp v 2 (μ.prod μ) := by
    refine MemLp.of_bound ((hv.mono (prod_sigma_mono (hm 0) (hl 0)) le_rfl).aestronglyMeasurable)
      (Real.pi / 2) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.arctan_mem_Ioo (F 0 z)).1.le,
      (Real.arctan_mem_Ioo (F 0 z)).2.le⟩
  have hlocal : hmem.toLp v ∈ lpMeas ℝ ℝ ((⨅ k, m k).prod (⨅ k, l k)) 2 (μ.prod μ) := by
    rw [← lpMeas_prod_iInf μ μ hm hl h g, Submodule.mem_iInf]
    intro k
    have heq : F 0 =ᵐ[μ.prod μ] F k :=
      (diag_ae he (hF 0) ((hF k).mono
        (prod_sigma_mono (h (Nat.zero_le _)) (g (Nat.zero_le _))) le_rfl)).mpr
        ((hdiag 0).symm.trans (hdiag k))
    refine mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,
      (Real.continuous_arctan.measurable.comp (hF k)).stronglyMeasurable, ?_⟩
    exact hmem.coeFn_toLp.trans (heq.fun_comp Real.arctan)
  obtain ⟨w, hw, hw'⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hlocal
  have heq := (diag_ae he hv (hw.measurable.mono
    (prod_sigma_mono (iInf_le m 0) (iInf_le l 0)) le_rfl)).mp
    (hmem.coeFn_toLp.symm.trans hw')
  have htan : Measurable Real.tan := by
    rw [show Real.tan = Real.sin / Real.cos from funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨_, (htan.comp (pair_rep hw.measurable)).stronglyMeasurable, ?_⟩
  filter_upwards [hdiag 0, heq] with ω h₁ h₂
  rw [Function.comp_apply, ← h₂, h₁]
  exact (Real.tan_arctan _).symm

theorem lpMeas_sup_iInf (hm : ∀ k, m k ≤ mΩ) (hl : ∀ k, l k ≤ mΩ)
    (h : Antitone m) (g : Antitone l) {k : ℕ} (he : EquivalentPair μ (m k) (l k)) :
    (⨅ j, lpMeas ℝ ℝ (m j ⊔ l j) 2 μ) = lpMeas ℝ ℝ ((⨅ j, m j) ⊔ (⨅ j, l j)) 2 μ := by
  refine le_antisymm ?_ (le_iInf fun j =>
    lpMeas_mono μ (sup_le_sup (iInf_le _ j) (iInf_le _ j)))
  have hshift (u : ℕ → MeasurableSpace Ω) (hu : Antitone u) :
      (⨅ j, u (k + j)) = ⨅ j, u j := by
    refine le_antisymm (le_iInf fun j => ?_) (le_iInf fun j => iInf_le _ (k + j))
    exact (iInf_le _ j).trans (hu (Nat.le_add_left j k))
  rw [← hshift m h, ← hshift l g]
  exact (le_iInf fun j => iInf_le _ (k + j)).trans
    (joint_le (m := fun j => m (k + j)) (l := fun j => l (k + j))
      (fun _ => hm _) (fun _ => hl _)
      (fun _ _ hij => h (Nat.add_le_add_left hij _))
      (fun _ _ hij => g (Nat.add_le_add_left hij _)) he)

end UniqueCFT.Entropy.Kosaki
end
