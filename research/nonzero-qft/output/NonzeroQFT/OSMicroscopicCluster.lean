module

public import NonzeroQFT.OSClusterProduct

/-! Transfer of product clustering from the cutoff fields to joint distributions. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory
open scoped BigOperators Topology

/-- The covariance of two products of smeared fields, with the second block translated
by `v`. -/
def mixedMomentCovariance (μ : FieldLaw) {n m : ℕ} (f : Fin n → RealTest)
    (g : Fin m → RealTest) (v : Point 2) : ℝ :=
  let gv := fun i => (g i).compSubConstCLM ℝ v
  mixedMoment μ (Fin.append f gv) - mixedMoment μ f * mixedMoment μ gv

/-- The qualitative spatial consequence of the lattice product covariance estimate
in `clustering.md`, equation (5.1), for compactly supported factors. At each fixed
large translation, the bound holds eventually along the mesh sequence. -/
def ProbeProductClustering (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (a : ℕ → ℝ) : Prop :=
  ∀ (n m : ℕ) (f : Fin n → RealTest) (g : Fin m → RealTest),
    (∀ i, HasCompactSupport (f i : Point 2 → ℝ)) → (∀ j, HasCompactSupport (g j : Point 2 → ℝ)) →
    ∀ ε : ℝ, 0 < ε →
    ∃ R > (0 : ℝ), ∀ v : Point 2, v 0 = 0 →
      R ^ 2 < ∑ i : Fin 2, v (Fin.succ i) ^ 2 →
      ∀ᶠ j in atTop, |mixedMomentCovariance (probeFieldLaw ν p (a j)) f g v| ≤ ε

/-- The cutoff covariance bound holds along any cofinal reindexing. -/
theorem ProbeProductClustering.comp {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} (h : ProbeProductClustering ν p a)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) : ProbeProductClustering ν p (a ∘ k) := by
  intro n m f g hf hg ε hε
  obtain ⟨R, hR, hb⟩ := h n m f g hf hg ε hε
  exact ⟨R, hR, fun v hv hlarge => hk.eventually (hb v hv hlarge)⟩

private theorem tendsto_mixedMomentCovariance {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw}
    (hm : ProbeMomentsConverge ν p a μ) {n m : ℕ} (f : Fin n → RealTest)
    (g : Fin m → RealTest) (v : Point 2) :
    Tendsto (fun j => mixedMomentCovariance (probeFieldLaw ν p (a j)) f g v)
      atTop (𝓝 (mixedMomentCovariance μ f g v)) := by
  let gv := fun i => (g i).compSubConstCLM ℝ v
  exact (hm (n + m) (Fin.append f gv)).2.2.sub ((hm n f).2.2.mul (hm m gv).2.2)

/-- At each large spatial translation, pass the covariance bound through cutoff moment
convergence and use Euclidean invariance for the translated marginal. -/
theorem ProbeProductClustering.realTensorClustering {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw} {M : MomentDistribution}
    (h : ProbeProductClustering ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (hrep : RepresentsFieldMoments μ M) (hi : IsEuclideanInvariant M) :
    RealTensorClustering M := by
  intro n m f g F G hf hg hF hG
  apply tendsto_spatialAtInfinity_iff.2
  intro ε hε
  obtain ⟨R, hR, hb⟩ := h n m f g hf hg (ε / 2) (by positivity)
  refine ⟨R, hR, fun v hv hlarge => ?_⟩
  let gv := fun i => (g i).compSubConstCLM ℝ v
  let Gv : Test 2 m := G.compSubConstCLM ℂ (fun _ => v)
  have hGv : IsRealTensor gv Gv := by
    intro x
    rw [SchwartzMap.compSubConstCLM_apply, hG]
    rfl
  have hMv : M m Gv = M m G := hi m 1 (-v) (by simp) G Gv (fun x => by
    simp only [Gv, SchwartzMap.compSubConstCLM_apply, Matrix.one_mulVec, sub_eq_add_neg]
    rfl)
  have hT : IsRealTensor (Fin.append f gv) (clusterTensor F G v) := by
    intro x
    rw [clusterTensor_apply, hF, hG, Fin.prod_univ_add, Complex.ofReal_mul]
    simp only [Fin.append_left, Fin.append_right, gv, SchwartzMap.compSubConstCLM_apply]
  have hlim := tendsto_mixedMomentCovariance hm f g v
  have hsmall : |mixedMomentCovariance μ f g v| ≤ ε / 2 :=
    le_of_tendsto ((continuous_abs.tendsto _).comp hlim) (hb v hv hlarge)
  rw [← hMv, hrep.apply_realTensor hT, hrep.apply_realTensor hF, hrep.apply_realTensor hGv,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hsmall.trans_lt (by linarith)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
