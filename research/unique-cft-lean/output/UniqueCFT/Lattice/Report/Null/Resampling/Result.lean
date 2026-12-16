module

public import UniqueCFT.Lattice.Report.Null.Resampling.Nested
public import UniqueCFT.Lattice.Report.Null.Rows

/-! A continuous lift of all invisible readings. Every finite
truncation is a continuous matrix of operators, and its limit is
continuous on the closed base kernel by uniform boundedness. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D TensorProduct Radial
open scoped Classical TensorProduct

local instance (priority := high) (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

local instance (Y : Type) : PolynormableSpace ℝ ↥(localized Y) := local_polynormable Y

local instance (Y : Type) : IsTopologicalAddGroup ↥(localized Y) :=
  (local_withSeminorms Y).isTopologicalAddGroup

local instance (priority := high) (Y : Type) : ContinuousSMul ℝ ↥(localized Y) :=
  (local_withSeminorms Y).continuousSMul


variable {A Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] [Fintype Y]
    (B : Base A) (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)

theorem base_continuous (u : Space Y) (k : ℕ) : Continuous (base w a u k) := by
  refine continuous_of_gauge _ fun p => ?_
  obtain ⟨d,D,_,hd⟩ := (real_regular w a u).polynomial p
  exact ⟨d,_,hd k⟩

theorem project_continuous (k : ℕ) : ContinuousRows (project B w a q k) := by
  intro c l
  refine continuous_of_gauge (entryMap (project B w a q k) c l) fun p => ?_
  obtain ⟨d,D,_,hd⟩ := project_bound B w a q l c p
  exact ⟨d,_,hd k⟩

omit [FiniteDimensional ℝ A] [Fintype Y] in
private theorem rows_identity :
    ContinuousRows (LinearMap.id : Module.End A (A ⊗[ℝ] ↥(localized Y))) := by
  intro c l
  simp only [LinearMap.id_apply,coefficient_tmul]
  exact (continuous_const (y := l c)).smul (continuous_id (X := ↥(localized Y)))

private theorem rows_change (k : ℕ) :
    ContinuousRows (Rapid.changeAt (Rapid.extend A (base w a (realPart B q)))
      (project B w a q) k) := by
  refine (rows_identity.sub (project_continuous B w a q k)).comp ?_
  cases k with
  | zero => exact rows_identity
  | succ k => exact continuous_baseChange A (base_continuous w a (realPart B q) k)

private theorem rows_partial (k : ℕ) :
    ContinuousRows (Rapid.partialSum (Rapid.extend A (base w a (realPart B q)))
      (project B w a q) k) := by
  intro c l
  simp only [Rapid.partialSum,LinearMap.sum_apply,map_sum]
  exact continuous_finsetSum _ fun j _ => rows_change B w a q j c l

omit [Fintype Y] in
private theorem limit_rows {N : Submodule ℝ ↥(localized Y)}
    (hN : IsClosed (N : Set ↥(localized Y)))
    (L : ℕ → Module.End A (A ⊗[ℝ] ↥(localized Y))) (hL : ∀ k, ContinuousRows (L k))
    (σ : A ⊗[ℝ] ↥N →ₗ[A] A ⊗[ℝ] ↥(localized Y))
    (ht : ∀ x, ((localRapid Y).tensor A).Tends
      (fun k => L k (N.subtype.baseChange A x)) (σ x)) :
    ContinuousRows (E := ↥N) (H := ↥(localized Y)) σ := by
  refine ContinuousRows.of_tends (N := N) (L := σ) hN
    (fun k => (L k).comp (N.subtype.baseChange A)) ?_ ht
  intro k c l
  simp only [LinearMap.comp_apply,LinearMap.baseChange_tmul,Submodule.subtype_apply]
  exact (hL k c l).comp continuous_subtypeVal

theorem continuous_lift (hc : Compatible w a q)
    (hN : IsClosed (kernelAt w a (realPart B q) : Set ↥(localized Y))) :
    ∃ σ : A ⊗[ℝ] ↥(kernelAt w a (realPart B q)) →ₗ[A] A ⊗[ℝ] ↥(localized Y),
      B.Small 1 (σ - (kernelAt w a (realPart B q)).subtype.baseChange A) ∧
      extended B w a q = LinearMap.range σ ∧ ContinuousRows (E := ↥(kernelAt w a (realPart B q))) (H := ↥(localized Y)) σ := by
  obtain ⟨σ,hσ,he,ht⟩ := extended_lift B w a q hc
  exact ⟨σ,hσ,he,limit_rows hN _ (rows_partial B w a q) σ ht⟩

end UniqueCFT.Report.Null.Resampling
end
