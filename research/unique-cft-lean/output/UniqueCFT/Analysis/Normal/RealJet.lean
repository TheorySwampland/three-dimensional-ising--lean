module

public import UniqueCFT.Analysis.Normal.JetCompose
public import UniqueCFT.Analysis.Normal.JetLimit

/-! Every real directional jet converges along the same ultrafilter
as the complex analytic family. -/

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

variable [CompleteSpace F]

theorem real_jet {f : E → F} (L : X →L[ℝ] E) (R : F →L[ℝ] Y) {x : X}
    (hf : AnalyticAt ℂ f (L x)) (n : ℕ) (v : Fin n → X) :
    iteratedFDeriv ℝ n (R ∘ f ∘ L) x v = R (iteratedFDeriv ℂ n f (L x) (L ∘ v)) := by
  have h : AnalyticAt ℝ f (L x) := hf.restrictScalars
  have hh : ContDiffAt ℝ n (f ∘ L) x := (h.comp (L.analyticAt x)).contDiffAt
  rw [R.iteratedFDeriv_comp_left hh (i := n) le_rfl]
  change R (iteratedFDeriv ℝ n (f ∘ L) x v) = _
  rw [jet_compose L h,← (show ContDiffAt ℂ n f (L x) from hf.contDiffAt).restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
  rfl

theorem real_cluster_jet (U : Ultrafilter J) (ho : IsOpen V)
    (hd : ∀ j, AnalyticOnNhd ℂ (Q j) V) (hk : IsCompact K)
    (hm : ∀ j, MapsTo (Q j) V K) (L : X →L[ℝ] E) (R : F →L[ℝ] Y)
    (hL : MapsTo L W V) :
    ∃ f : X → Y, AnalyticOnNhd ℝ f W ∧ MapsTo f W (R '' K) ∧
      (∀ x ∈ W, Tendsto (fun j => R (Q j (L x))) U (𝓝 (f x))) ∧
      (∀ x ∈ W, ∀ v, Tendsto (fun j => fderiv ℝ (R ∘ Q j ∘ L) x v) U
        (𝓝 (fderiv ℝ f x v))) ∧
      (∀ x ∈ W, ∀ n, ∀ v : Fin n → X, Tendsto (fun j => iteratedFDeriv ℝ n
        (R ∘ Q j ∘ L) x v) U (𝓝 (iteratedFDeriv ℝ n f x v))) ∧
      ∀ x ∈ W, IsCompactOperator (fderiv ℝ f x) := by
  obtain ⟨g,ha,hg,ht,hd',hc⟩ := cluster U ho hd hk hm
  refine ⟨R ∘ g ∘ L,?_,fun _ hx => mem_image_of_mem R (hg (hL hx)),?_,?_,?_,?_⟩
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
  · intro x hx n v
    obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hk.isBounded
    have hb (j) (y) (hy : y ∈ V) := hM _ (hm j hy)
    simp only [real_jet L R (ha _ (hL hx)),real_jet L R (hd _ _ (hL hx))]
    exact (R.continuous.tendsto _).comp (jet_tendsto ho hd hb ht n _ (hL hx) (L ∘ v))
  intro x hx
  rw [real_derivative L R (ha _ (hL hx)).differentiableAt]
  exact ((hc _ (hL hx)).comp_clm L).clm_comp R

end UniqueCFT.NormalFamily
end
