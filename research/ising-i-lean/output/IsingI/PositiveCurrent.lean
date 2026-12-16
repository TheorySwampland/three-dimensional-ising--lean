module

public import IsingI.PositiveCurrent.Agree
public import IsingI.PositiveCurrent.Expand
public import IsingI.PositiveCurrent.Jensen
public import IsingI.PositiveCurrent.Mark
public import IsingI.PositiveCurrent.Response
public import IsingI.PositiveCurrent.Weighted

/-!
# The positive-field anti-bubble inequality

Two independent replicas separate into agreement and disagreement domains.
The interaction doubles on both and the field vanishes on the disagreement
domain. Subset convolution removes every marked component from the agreement
domain. The remaining two replicas recover the zero-field graph, with a
nonnegative law on induced domains. Differentiating a distinguished
component gives the two- and four-mark factors, including repeated endpoints.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- Zero-field removal of all components carrying field marks. -/
theorem componentIdentity (f : V → ℝ) : g.ComponentIdentity f :=
  g.componentIdentity_of_first f (g.repMoment_first f)

/-- A common probability distribution on induced zero-field graphs represents
every field covariance and controls the field response deficit. -/
theorem exists_field_residual (f : V → ℝ) (h : ℝ) (hf : ∀ i, 0 ≤ f i) (hh : 0 ≤ h) :
    ∃ w : Finset V → ℝ, (∀ D, 0 ≤ w D) ∧ (∑ D, w D = 1) ∧
      (∀ i j, ∑ D, w D * g.domainCorr i j D = g.fieldCov f h i j) ∧
      h^3 / 3 * (∑ D, w D * g.domainDeficit f D) ≤
        g.fieldMean f h - h * bilinearSum Finset.univ f (g.fieldCov f h) := by
  have hc := g.componentIdentity f
  have hr := g.replicaIdentity f
  obtain ⟨W, hw, hs⟩ := g.exists_marked_weight f hf hc h hh
  exact ⟨g.residualWeight f h W, g.residualWeight_nonneg f h hw,
    g.residualWeight_sum f h hs, g.residual_cov f h hr hs, g.residual_gap f h hf hh hc hr hs⟩

theorem fieldCov_nonneg (f : V → ℝ) (h : ℝ) (hf : ∀ i, 0 ≤ f i) (hh : 0 ≤ h)
    (i j : V) : 0 ≤ g.fieldCov f h i j := by
  obtain ⟨w, hw, _, hcov, _⟩ := g.exists_field_residual f h hf hh
  rw [← hcov]
  refine Finset.sum_nonneg fun D _ => mul_nonneg (hw D) ?_
  unfold domainCorr
  split
  · exact g.corr_nonneg _ _ _
  · exact le_rfl

theorem fieldCov_le_corr (f : V → ℝ) (h : ℝ) (hf : ∀ i, 0 ≤ f i) (hh : 0 ≤ h)
    (i j : V) : g.fieldCov f h i j ≤ g.corr Finset.univ i j := by
  obtain ⟨w, hw, hw1, hcov, _⟩ := g.exists_field_residual f h hf hh
  rw [← hcov]
  calc
    _ ≤ ∑ D, w D * g.corr Finset.univ i j := by
      refine Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left ?_ (hw D)
      unfold domainCorr
      split
      · exact g.corr_mono (Finset.subset_univ D) i j
      · exact g.corr_nonneg _ _ _
    _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]

theorem fieldMean_gap_nonneg (f : V → ℝ) (h : ℝ) (hf : ∀ i, 0 ≤ f i) (hh : 0 ≤ h) :
    0 ≤ g.fieldMean f h - h * bilinearSum Finset.univ f (g.fieldCov f h) := by
  obtain ⟨w, hw, _, _, hgap⟩ := g.exists_field_residual f h hf hh
  exact le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun D _ =>
    mul_nonneg (hw D) (g.domainDeficit_nonneg f hf D))) hgap

/-- The weighted finite-graph positive-field inequality, with no support
or strict positivity assumptions on either weight. -/
theorem fieldAntiBubble (f a : V → ℝ) (h : ℝ) (hf : ∀ i, 0 ≤ f i) (ha : ∀ i, 0 ≤ a i)
    (hh : 0 ≤ h) :
    h^3 / 27 * (∑ i, a i * (∑ j, f j * g.fieldCov f h i j)^2)^2 ≤
      (g.fieldMean f h - h * bilinearSum Finset.univ f (g.fieldCov f h)) *
        (∑ i, ∑ j, a i * a j * g.corr Finset.univ i j * g.fieldCov f h i j) := by
  obtain ⟨w, hw, hw1, hcov, hgap⟩ := g.exists_field_residual f h hf hh
  exact g.fieldAntiBubble_of_domain f a h hf ha hh w hw hw1 hcov
    (g.domainDeficit_nonneg f hf) hgap (g.domainAntiBubble f a hf ha)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
