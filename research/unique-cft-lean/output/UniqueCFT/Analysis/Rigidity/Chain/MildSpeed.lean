module

public import UniqueCFT.Analysis.Rigidity.Chain.MildHilbert
public import UniqueCFT.Analysis.Rigidity.Chain.Norm
public import UniqueCFT.Analysis.Rigidity.Chain.MildExact

/-! Radial contraction with a horizontal allowance for the points of a finite polygon,
with the same energy available on every smaller ball. The short
passage to a zero follows from the analytic squared residual. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Filter Set Metric
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E}

def LocalMild (f : E → E) : Prop :=
  ∀ r > (0:ℝ), ∃ S ∈ 𝓝 (0:E), S ⊆ closedBall (0:E) r ∧ IsCompact S ∧
    MildHilbertStep S f ∧ ∃ D > (0:ℝ), ∃ α ∈ Ioc (0:ℝ) 1,
      Passage S (fun x => ‖f x‖) D α

def LocalMildSpeed (f : E → E) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E,
    ∃ C > (0:ℝ), ∃ r > (0:ℝ), MildSpeed (closedBall 0 r) (fun x => ‖e.symm (f (e x))‖^2) C

theorem MildSpeed.mono {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S T : Set Y} {F : Y → ℝ} {C : ℝ} (h : MildSpeed S F C) (ht : T ⊆ S) :
    MildSpeed T F C := fun n p hp => h n p (fun i hi => ht (hp i hi))

theorem LocalMildSpeed.localMild [FiniteDimensional ℝ E] (h : LocalMildSpeed f)
    (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) : LocalMild f := by
  obtain ⟨e,C,hC,r,hr,hs⟩ := h
  intro R hR
  let Y := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let g : Y → Y := fun x => e.symm (f (e x))
  have hg : AnalyticAt ℝ g 0 :=
    (e.symm.toContinuousLinearMap.analyticAt _).comp
      ((show AnalyticAt ℝ f (e 0) by rwa [map_zero]).comp (e.toContinuousLinearMap.analyticAt _))
  have h₀ : Tendsto e (𝓝 0) (𝓝 0) := by simpa only [map_zero] using e.continuous.tendsto 0
  obtain ⟨s,hp,hd⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hg.eventually_analyticAt.and (h₀.eventually
      (show ∀ᶠ y in 𝓝 (0:E), y ∈ closedBall 0 R from closedBall_mem_nhds _ hR)))
  let B := closedBall (0:Y) (min r s)
  have hm : 0 < min r s := lt_min hr hp
  have he (y : Y) (hy : y ∈ B) := hd (closedBall_subset_closedBall (min_le_right _ _) hy)
  have hn : e '' B ∈ 𝓝 (0:E) := by
    have hB : e '' B = e.symm ⁻¹' B := by
      ext y
      constructor
      · rintro ⟨z,hz',rfl⟩
        simpa only [mem_preimage,e.symm_apply_apply] using hz'
      intro hy
      exact ⟨e.symm y,hy,e.apply_symm_apply y⟩
    rw [hB]
    exact (show Tendsto e.symm (𝓝 0) (𝓝 0) by
      simpa only [map_zero] using e.symm.continuous.tendsto 0) (closedBall_mem_nhds _ hm)
  refine ⟨e '' B,hn,image_subset_iff.mpr (fun y hy => (he y hy).2),
    (isCompact_closedBall _ _).image e.continuous,⟨e,C,hC,?_⟩,
    Passage.of_analytic hf hz hn⟩
  rw [Set.preimage_image_eq _ e.injective]
  refine (hs.mono (closedBall_subset_closedBall (min_le_left _ _))).step hC.le
    (fun _ _ => norm_nonneg _) ?_
  intro y hy
  exact DifferentiableAt.norm_sq ℝ (he y hy).1.differentiableAt

def AnalyticMotion : Prop :=
  ∀ (d : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ), AnalyticAt ℝ F 0 → F 0 = 0 →
    (∀ x, 0 ≤ F x) → ∃ C > (0:ℝ), ∃ r > (0:ℝ), MildSpeed (closedBall 0 r) F C

theorem AnalyticMotion.at_zero [FiniteDimensional ℝ E] (h : AnalyticMotion)
    (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) : LocalMildSpeed f := by
  let Y := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : Y ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let g : Y → Y := fun x => e.symm (f (e x))
  let B : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  have hg : AnalyticAt ℝ g 0 :=
    (e.symm.toContinuousLinearMap.analyticAt _).comp
      ((show AnalyticAt ℝ f (e 0) by rwa [map_zero]).comp (e.toContinuousLinearMap.analyticAt _))
  have ha : AnalyticAt ℝ (fun x => ‖g x‖^2) 0 := by
    have he : (fun x => ‖g x‖^2) = fun x => B (g x) (g x) :=
      funext fun x => (real_inner_self_eq_norm_sq (g x)).symm
    rw [he]
    exact (B.analyticAt_bilinear _).comp (hg.prod hg)
  exact ⟨e,h _ _ ha (by simp [hz]) (fun _ => sq_nonneg _)⟩

end UniqueCFT.Rigidity.Chain
end
