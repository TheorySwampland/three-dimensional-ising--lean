module

public import UniqueCFT.Lattice.Report.Null.Conditional
public import UniqueCFT.Lattice.Report.Automatic

/-! Exact resampling of the pointwise infinite report law. Conditional
expectations agree everywhere by continuity and full support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory Instrument Filter QFTModel.Ising3D
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ} (W : Allowed P s) (a : P.menu.A) {S O : Finset Site}
    [t : TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {f g : (Site → P.menu.A) → ℝ}

theorem law_continuous (i : Site) (b : P.menu.A) :
    Continuous (fun x => (W.conditional i x).mass b) := by
  have he : t = ⊥ := DiscreteTopology.eq_bot
  subst t
  exact W.limit.continuous W.specification i b

theorem project_continuous (S : Finset Site) (hf : Continuous f) :
    Continuous (resample W.conditional a S f) :=
  resample_continuous (law_continuous W) a S hf

omit [DiscreteTopology P.menu.A] in
theorem bounded (hf : Continuous f) : ∃ B : ℝ, ∀ x, |f x| ≤ B := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨B,fun x => by rw [← Real.norm_eq_abs]; exact hB x (Set.mem_univ _)⟩

variable [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]

theorem integrable (hf : Continuous f) :
    Integrable f (table W.copies ν.val) := by
  obtain ⟨B,hB⟩ := bounded hf
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable B (.of_forall fun x =>
    by rw [Real.norm_eq_abs]; exact hB x)

theorem project_ae (S : Finset Site) (hf : Continuous f) :
    resample W.conditional a S f =ᵐ[table W.copies ν.val]
      (table W.copies ν.val)[f | cylinderEvents {i | i ∉ S}] := by
  obtain ⟨_,hB⟩ := bounded hf
  exact resample_eq_condExp W.limit a (Outside.cube S) hf.measurable hB

theorem expectation (S : Finset Site) (hf : Continuous f) :
    (∫ x, resample W.conditional a S f x ∂table W.copies ν.val) =
      ∫ x, f x ∂table W.copies ν.val := by
  rw [integral_congr_ae (project_ae W a S hf)]
  exact integral_condExp cylinderEvents_le_pi

theorem exterior_mean (h : Disjoint O S) (hg : Reads O g) (hf : Continuous f) :
    (∫ x, g x * resample W.conditional a S f x ∂table W.copies ν.val) =
      ∫ x, g x * f x ∂table W.copies ν.val := by
  have : Nonempty P.menu.A := ⟨a⟩
  refine (integral_congr_ae ?_).trans (expectation W a S (hg.continuous.mul hf))
  refine .of_forall fun x => ?_
  dsimp only
  rw [resample_apply,resample_apply,←Law.mean_const_mul]
  refine congrArg (Law.mean _) (funext fun z => congrArg (· * _) ?_)
  exact hg _ _ fun j hj => by simp [overwrite,Finset.disjoint_left.mp h hj]

omit [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A] in
theorem tower (h : O ⊆ S) (hf : Continuous f) :
    resample W.conditional a S (resample W.conditional a O f) =
      resample W.conditional a S f := by
  let _ : MeasurableSpace P.menu.A := ⊤
  have hm : cylinderEvents (X := fun _ : Site => P.menu.A) {i | i ∉ S} ≤
      cylinderEvents {i | i ∉ O} := cylinderEvents_mono fun _ hi ho => hi (h ho)
  refine Measure.eq_of_ae_eq (μ := table W.copies ν.val) ?_
    (project_continuous W a S (project_continuous W a O hf)) (project_continuous W a S hf)
  refine (project_ae W a S (project_continuous W a O hf)).trans ?_
  exact (condExp_congr_ae (project_ae W a O hf)).trans
    ((condExp_condExp_of_le hm cylinderEvents_le_pi).trans (project_ae W a S hf).symm)

end UniqueCFT.Report.Null
end
