module

public import NonzeroQFT.JointMeasureRMK
public import NonzeroQFT.JointMeasureCutoff

/-! Positive Radon measures representing the joint field moments on compact tests. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory Filter
open scoped Topology

/-- The Radon measure represents the complex distribution on every compactly
supported Schwartz test. This includes tests meeting the coincidence diagonals. -/
def RepresentsJointMeasure (M : MomentDistribution) (n : ℕ) (ρ : Measure (Config 2 n)) : Prop :=
  ρ.Regular ∧ ∀ f : Test 2 n, HasCompactSupport (f : Config 2 n → ℂ) →
    Integrable (f : Config 2 n → ℂ) ρ ∧ M n f = ∫ x, f x ∂ρ

/-- Positivity of the actual lattice correlations gives a Radon measure in each
arity, before any spatial symmetry or regularity of its density is imposed. -/
theorem CutoffJointConvergenceAlong.exists_jointMeasure {ν : CriticalState}
    {p : NormalizationProbe} {a : ℕ → ℝ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν.val p a M l) (ha : ∀ j, 0 < a j) (n : ℕ) :
    ∃ ρ : Measure (Config 2 n), RepresentsJointMeasure M n ρ := by
  let embed : SchwartzMap (Config 2 n) ℝ →L[ℝ] Test 2 n := SchwartzMap.postcompCLM Complex.ofRealCLM
  let L := Complex.reCLM.comp (((M n).restrictScalars ℝ).comp embed)
  have hL (f : SchwartzMap (Config 2 n) ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ L f := by
    exact hc.re_nonneg ha (embed f) hf
  obtain ⟨ρ, hρ, hreal⟩ := NonzeroQFT.exists_regularMeasure_of_nonneg_schwartz L.toLinearMap hL
  let : ρ.Regular := hρ
  have hval (f : SchwartzMap (Config 2 n) ℝ) (hf : HasCompactSupport (f : Config 2 n → ℝ)) :
      M n (embed f) = (∫ x, f x ∂ρ : ℝ) := by
    apply Complex.ext
    · exact (hreal f hf).2
    · exact hc.im_eq_zero_of_real ha (embed f) (fun _ => rfl)
  refine ⟨ρ, hρ, ?_⟩
  intro F hF
  have hint := F.continuous.integrable_of_hasCompactSupport hF (μ := ρ)
  let u := F.postcompCLM Complex.reCLM
  let v := F.postcompCLM Complex.imCLM
  have huv : F = embed u + Complex.I • embed v := by
    ext x
    exact (Complex.re_add_im (F x)).symm.trans (by simp [embed, u, v, mul_comm])
  refine ⟨hint, ?_⟩
  calc
    M n F = M n (embed u) + Complex.I * M n (embed v) := by
      conv_lhs => rw [huv, map_add, map_smul]
      rfl
    _ = (∫ x, (F x).re ∂ρ : ℝ) + Complex.I * (∫ x, (F x).im ∂ρ : ℝ) := by
      rw [hval u (hF.comp_left (g := Complex.re) rfl), hval v (hF.comp_left (g := Complex.im) rfl)]
      rfl
    _ = ∫ x, F x ∂ρ := by
      rw [mul_comm Complex.I]
      exact integral_re_add_im hint

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
