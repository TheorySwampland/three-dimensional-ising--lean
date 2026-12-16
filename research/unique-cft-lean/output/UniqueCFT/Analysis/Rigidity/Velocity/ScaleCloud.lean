module

public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleObservation
public import UniqueCFT.Analysis.Rigidity.Velocity.BallProfile

/-! One velocity drives several configurations. The tuple of radii
is observed along with the points in each configuration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Set Filter
open scoped Topology Classical

variable {E W I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype I] [Fintype J] [NormedAddCommGroup W] [NormedSpace ℝ W] {F : E → ℝ}

def tracks (F : E → ℝ) (C : ℝ) (q : J → E) (z v : Cloud E J) : Prop :=
  ∃ k ∈ Icc (1:ℝ) C, v.1.2 = -k*z.1.2 ∧
    ∀ j, Motion F C (feature q j z) (fderiv ℝ (feature q j) z v)

theorem joint_clouds [FiniteDimensional ℝ E] (hs : Simultaneous W)
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (q : I → J → E) (L : I → W →L[ℝ] Cloud E J)
    (S : Finset (W → ℝ)) (hS : ∀ f ∈ S, AnalyticAt ℝ f 0 ∧ f 0 = 0) :
    ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 (0:W), ∃ v : W,
      (∀ i, tracks F C (q i) (L i z) (L i v)) ∧
      ∀ f ∈ S, ∃ k ∈ Icc (1:ℝ) C, fderiv ℝ f z v = -k*f z := by
  let A := fun p : I × Option (J × Option Bool) => feature (q p.1) p.2 ∘ L p.1
  let B := fun i => (radius (E := E) (ι := J)).comp (L i)
  let T := Finset.univ.image (fun i => ⇑(B i))
  have ha (p) : AnalyticAt ℝ (A p) 0 :=
    (feature_analytic _ _).comp_of_eq ((L p.1).analyticAt 0) (map_zero _)
  have h0 (p) : A p 0 = 0 := by simp only [A,Function.comp_apply,map_zero,feature_zero]
  have ht : ∀ f ∈ S ∪ T, AnalyticAt ℝ f 0 ∧ f 0 = 0 := by
    intro f hf
    rcases Finset.mem_union.mp hf with h|h
    · exact hS f h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(B i).analyticAt 0,map_zero _⟩
  obtain ⟨C,hC,h⟩ := joint_observations hs A ha h0 hF hz hn _ ht
  have hu : ∀ᶠ z in 𝓝 (0:W), ∀ i j, AnalyticAt ℝ (feature (q i) j) (L i z) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((L i).continuous.tendsto' 0 0 (map_zero _)).eventually
        (feature_analytic (q i) j).eventually_analyticAt
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hu] with z hh h'
  obtain ⟨v,hv,hr⟩ := hh
  refine ⟨v,fun i => ?_,fun f hf => hr f (Finset.mem_union_left _ hf)⟩
  obtain ⟨k,hk,hk'⟩ := hr (B i) (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [(B i).hasFDerivAt.fderiv] at hk'
  refine ⟨k,hk,hk',fun j => ?_⟩
  have hm := hv (i,j)
  change Motion F C _ (fderiv ℝ (feature (q i) j ∘ L i) z v) at hm
  rw [((h' i j).differentiableAt.hasFDerivAt.comp z (L i).hasFDerivAt).fderiv] at hm
  exact hm

abbrev Concentric (E I J : Type*) := (E × (I → ℝ)) × (I → J → E)

def select (i : I) : Concentric E I J →L[ℝ] Cloud E J :=
  let x : Concentric E I J →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E (I → ℝ)).comp (ContinuousLinearMap.fst _ _ _)
  let r : Concentric E I J →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.snd ℝ E (I → ℝ)).comp (ContinuousLinearMap.fst _ _ _))
  let q : Concentric E I J →L[ℝ] (J → E) :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd _ _ _)
  (x.prod r).prod q

omit [Fintype I] [Fintype J] in theorem select_apply (i : I) (z : Concentric E I J) :
    select i z = ((z.1.1,z.1.2 i),z.2 i) := rfl

end UniqueCFT.Rigidity.Velocity.Ball
end
