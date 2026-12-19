module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Ward
import UniqueCFT.Conformal.Domain.WordDifference

/-! Differentiate a joint magnetic moment by replacing one test at a time.
The secants converge in Schwartz space, including for overlapping tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open Filter QFTInfra.Foundation UniqueCFT.GNS
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {μ : FieldLaw} {M : MomentDistribution} {n : ℕ}

private theorem joint_moment (hM : RepresentsFieldMoments μ M) (f : Fin n → RealTest) :
    mixedMoment μ f = (M n (joint f)).re := by
  obtain ⟨_, t, ht, hm⟩ := hM n f
  have he : t = joint f := by
    ext x
    rw [ht, joint_apply, Complex.ofReal_prod]
  rw [← he, hm, Complex.ofReal_re]

private def slot (hM : RepresentsFieldMoments μ M) (f : Fin n → RealTest) (i : Fin n) :
    RealTest →ₗ[ℝ] ℝ where
  toFun g := mixedMoment μ (Function.update f i g)
  map_add' u v := by
    simp only [joint_moment hM, joint_update_add, map_add, Complex.add_re]
  map_smul' c u := by
    rw [joint_moment hM, joint_moment hM, joint_update_smul, map_smul, Complex.coe_smul,
      Complex.smul_re, RingHom.id_apply]

private theorem slot_apply (hM : RepresentsFieldMoments μ M) (f : Fin n → RealTest)
    (i : Fin n) (u : RealTest) :
    slot hM f i u = mixedMoment μ (Function.update f i u) := rfl

private theorem difference (hM : RepresentsFieldMoments μ M) (f g : Fin n → RealTest)
    (a : ℝ) :
    a • (mixedMoment μ g - mixedMoment μ f) =
      ∑ i : Fin n, mixedMoment μ
        (Function.update (replacePrefix f g i.val) i (a • (g i - f i))) := by
  let X (k : ℕ) := mixedMoment μ (replacePrefix f g k)
  have he (i : Fin n) :
      mixedMoment μ (Function.update (replacePrefix f g i.val) i (a • (g i - f i))) =
        a • (X (i.val + 1) - X i.val) := by
    rw [← slot_apply hM, map_smul, map_sub, slot_apply, slot_apply, replacePrefix_next,
      replacePrefix_same]
  simp_rw [he]
  rw [← Finset.smul_sum, Fin.sum_univ_eq_sum_range (fun k => X (k + 1) - X k),
    Finset.sum_range_sub X]
  simp only [X, replacePrefix_all, replacePrefix_zero]

/-- The moment derivative for any path with a strong Schwartz derivative
in every slot. Only the test at the base point occurs in the other slots. -/
theorem moment_path (hM : RepresentsFieldMoments μ M) {F : ℝ → Fin n → RealTest}
    {D : Fin n → RealTest}
    (hq : ∀ i, Tendsto (fun t : ℝ => t⁻¹ • (F t i - F 0 i)) (𝓝[≠] 0) (𝓝 (D i))) :
    HasDerivAt (fun t => mixedMoment μ (F t))
      (∑ i, mixedMoment μ (Function.update (F 0) i (D i))) 0 := by
  have hc : Continuous (fun f : Fin n → RealTest => mixedMoment μ f) := by
    simp_rw [joint_moment hM]
    exact Complex.continuous_re.comp ((M n).continuous.comp continuous_joint)
  have ht (i : Fin n) : Tendsto (fun t => F t i) (𝓝[≠] 0) (𝓝 (F 0 i)) := by
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h := (h₀.smul (hq i)).add_const (F 0 i)
    rw [zero_smul, zero_add] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rw [smul_inv_smul₀ ht, sub_add_cancel]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, difference hM]
  refine tendsto_finsetSum _ fun i _ => (hc.tendsto _).comp ?_
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases he : j = i
  · subst j
    simp only [Function.update_self]
    exact hq i
  · simp only [Function.update_of_ne he, replacePrefix]
    split
    · exact ht j
    · exact tendsto_const_nhds

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {R : WightmanFamily 2}
    {Δ : ℝ} {T : StressInsertion}

/-- A path implementing the infinitesimal Ward variation on each test
differentiates to the original smeared stress insertion. -/
theorem ward_moment_path (h : IsMagneticCFTLimit ν z μ R Δ)
    (hw : HasWardIdentity μ Δ T) {F : ℝ → Fin n → RealTest}
    (hf : IsCompactFamily (F 0)) (w : Fin 3 → RealTest) (hwc : IsCompactFamily w)
    (hq : ∀ i, Tendsto (fun t : ℝ => t⁻¹ • (F t i - F 0 i)) (𝓝[≠] 0)
      (𝓝 (wardTest Δ w (F 0 i)))) :
    HasDerivAt (fun t => mixedMoment μ (F t)) (T.smeared n (strain w) (F 0)) 0 := by
  obtain ⟨_, ⟨_, hM, _⟩, _⟩ := h.2.2.1.2
  rw [hw n _ hf w hwc]
  exact moment_path hM hq

end StressTensor.IsingIII.WardCharge.Observable
end
