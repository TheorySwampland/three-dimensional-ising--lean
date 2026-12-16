module

public import UniqueCFT.Analysis.Normal.Cluster
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! Real analytic charts obtained by continuous real linear inclusion
and readout from the complex normal family. The derivative retains
both compactness and the limit formula on every real direction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Filter Set
open scoped Topology

variable {J X Y E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q : J → E → F} {V : Set E} {W : Set X} {K : Set F}

theorem real_derivative (L : X →L[ℝ] E) (R : F →L[ℝ] Y) {x : X} {f : E → F}
    (hd : DifferentiableAt ℂ f (L x)) :
    fderiv ℝ (R ∘ f ∘ L) x = R.comp (((fderiv ℂ f (L x)).restrictScalars ℝ).comp L) :=
  (R.hasFDerivAt.comp x ((hd.hasFDerivAt.restrictScalars ℝ).comp x L.hasFDerivAt)).fderiv

variable [CompleteSpace F]

theorem real_cluster (U : Ultrafilter J) (ho : IsOpen V)
    (hd : ∀ j, AnalyticOnNhd ℂ (Q j) V) (hk : IsCompact K)
    (hm : ∀ j, MapsTo (Q j) V K) (L : X →L[ℝ] E) (R : F →L[ℝ] Y)
    (hL : MapsTo L W V) :
    ∃ f : X → Y, AnalyticOnNhd ℝ f W ∧ MapsTo f W (R '' K) ∧
      (∀ x ∈ W, Tendsto (fun j => R (Q j (L x))) U (𝓝 (f x))) ∧
      (∀ x ∈ W, ∀ v, Tendsto (fun j => fderiv ℝ (R ∘ Q j ∘ L) x v) U
        (𝓝 (fderiv ℝ f x v))) ∧ ∀ x ∈ W, IsCompactOperator (fderiv ℝ f x) := by
  obtain ⟨g,ha,hg,ht,hd',hc⟩ := cluster U ho hd hk hm
  refine ⟨R ∘ g ∘ L,?_,fun _ hx => mem_image_of_mem R (hg (hL hx)),?_,?_,?_⟩
  · intro x hx
    have hu : AnalyticAt ℝ g (L x) := (ha _ (hL hx)).restrictScalars
    exact (R.analyticAt _).comp (hu.comp (L.analyticAt x))
  · intro x hx
    exact (R.continuous.tendsto _).comp (ht _ (hL hx))
  · intro x hx v
    have he (j : J) := real_derivative L R ((hd j _ (hL hx)).differentiableAt)
    simp only [he,real_derivative L R (ha _ (hL hx)).differentiableAt,
      ContinuousLinearMap.comp_apply]
    exact (R.continuous.tendsto _).comp (hd' _ (hL hx) (L v))
  intro x hx
  rw [real_derivative L R (ha _ (hL hx)).differentiableAt]
  exact ((hc _ (hL hx)).comp_clm L).clm_comp R

end UniqueCFT.NormalFamily
end
