module

public import UniqueCFT.Model.Report.Readout
public import UniqueCFT.Limit.OrbitFixed

/-! Two distinct stable states are separated by one compact cosine
inside the reference cell. This only uses bounded time shifts on the
chosen stable set. No global scale covariance is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Selection
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {μ η : FieldLaw} {G : Set LawProfile}
    {x y : LawProfile} {r : ℝ}

theorem fixed_of_stable (hs : StableOn (magneticOrbit ν p) G)
    (hμ : μ ∈ magneticLimitSet ν p) (hx : lawProfile μ ∈ G) : IsFixedTangent p μ := by
  have h : lawProfile μ ∈ clusterSet (magneticOrbit ν p) := by
    rw [← image_magneticLimitSet]
    exact Set.mem_image_of_mem _ hμ
  obtain ⟨t,ht,hx'⟩ := h
  intro b hb
  let u := fun j => t j + (-Real.log b)
  have he (j) : u j - t j = -Real.log b := by simp [u]
  have hd : Tendsto (fun j => u j - t j) atTop (𝓝 (-Real.log b)) :=
    tendsto_const_nhds.congr fun j => (he j).symm
  have hu := hs t u _ hx ht hx' ⟨|-Real.log b|,.of_forall fun j => (congrArg abs (he j)).le⟩
  have hl := magneticOrbit_tendsto_of_offset ht hx' hd
  have hfix := injective_lawProfile (tendsto_nhds_unique hl hu)
  have hh : ∀ h : 0 < Real.exp (- -Real.log b),
      transportLaw p μ (Real.exp (- -Real.log b)) h = μ := fun _ => hfix
  rw [neg_neg,Real.exp_log hb] at hh
  exact hh hb

theorem fixed_law_ext (hμ : μ ∈ magneticLimitSet ν p) (hη : η ∈ magneticLimitSet ν p)
    (hm : IsFixedTangent p μ) (hn : IsFixedTangent p η) (hp : HasCompactSupport ⇑p.test)
    (h : ∀ f : RealTest, tsupport ⇑f ⊆ Metric.closedBall 0 (1/4) →
      fieldCosine μ f = fieldCosine η f) : μ = η := by
  obtain ⟨_,ha⟩ := hμ
  obtain ⟨_,hb⟩ := hη
  have hmarg (f : RealTest) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 (1/4)) :
      μ.toMeasure.map (fun ω => ω f) = η.toMeasure.map (fun ω => ω f) :=
    marginal_eq_of_nonneg_cosine ha hb f fun t _ =>
      h _ ((tsupport_smul_subset_right (fun _ => t) ⇑f).trans hf)
  apply field_law_ext_of_compact_characteristic
  intro f hf
  obtain ⟨l,hl,hq⟩ := ((Orbit.eventually_inside (by decide : 1 < 2) hf).and
    (Orbit.eventually_inside (by decide : 1 < 2) hp)).exists
  have ht : 0 < ((2:ℕ):ℝ)^l := by positivity
  rw [← hm _ ht,← hn _ ht,fieldCharacteristic_eq_charFun,fieldCharacteristic_eq_charFun,
    Orbit.transport_marginal,Orbit.transport_marginal,hmarg _ hl,hmarg _ hq]

theorem separating_cosine (hs : StableOn (magneticOrbit ν p) G)
    (hg : G ⊆ clusterSet (magneticOrbit ν p)) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (hx : x ∈ G) (hy : y ∈ G) (hne : x ≠ y) :
    ∃ (f : RealTest) (F : LawProfile → ℝ) (ε : ℝ), tsupport ⇑f ⊆ Metric.closedBall 0 (1/4) ∧
      ReadsCosine ν p f F ∧ 0 < ε ∧ ε + ε < dist (F x) (F y) := by
  obtain ⟨a,μ,hμ,rfl⟩ := mem_clusterSet_magneticOrbit_iff.mp (hg hx)
  obtain ⟨b,η,hη,rfl⟩ := mem_clusterSet_magneticOrbit_iff.mp (hg hy)
  have hm : μ ∈ magneticLimitSet ν p := ⟨a,hμ⟩
  have hn : η ∈ magneticLimitSet ν p := ⟨b,hη⟩
  have hp' : HasCompactSupport ⇑p.test :=
    (isCompact_closedBall (0 : Point 2) r).of_isClosed_subset (isClosed_tsupport _) hp
  have he : ¬ ∀ f : RealTest, tsupport ⇑f ⊆ Metric.closedBall 0 (1/4) →
      fieldCosine μ f = fieldCosine η f := fun h =>
    hne (congrArg lawProfile (fixed_law_ext hm hn (fixed_of_stable hs hm hx)
      (fixed_of_stable hs hn hy) hp' h))
  push Not at he
  obtain ⟨f,hf,hne'⟩ := he
  obtain ⟨F,hF⟩ := exists_cosine_reading ν p f
  have hd : 0 < dist (F (lawProfile μ)) (F (lawProfile η)) := by
    rw [hF.2 μ hm,hF.2 η hn]
    exact dist_pos.mpr hne'
  exact ⟨f,F,dist (F (lawProfile μ)) (F (lawProfile η))/3,hf,hF,by positivity,by linarith⟩

end UniqueCFT.Report
end
