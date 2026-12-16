module

public import UniqueCFT.Model.Report.ProbeWindow
public import UniqueCFT.Lattice.Report.AtField
import IsingI.Moments
import Mathlib.Tactic.Linarith

/-! At a stable magnetic tangent there is a uniform gain slope.
The probe is chosen before the menu and its support can be as small
as required by the coarsening protocol. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Probe

open Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Selection
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {G : Set LawProfile}
    {x : LawProfile} {δ r : ℝ} {f : RealTest}

theorem neighborhood (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw)
    (f : RealTest) (hd : 0 < δ) :
    ∃ V : Set LawProfile, IsOpen V ∧ lawProfile μ ∈ V ∧
      ∀ᶠ m : ℕ in atTop, magneticOrbit ν p (Real.log (m:ℝ)) ∈ V →
        |reading (normalizedFieldLaw ν p (m:ℝ)⁻¹) f - reading μ f| ≤ δ := by
  have ht : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have hl := ((continuous_reading f).tendsto μ).comp
    (tendsto_law_atField (ν := ν) (p := p))
  have hi := Metric.tendsto_nhds.mp hl δ hd
  rw [atField_eq_profile,eventually_inf] at hi
  obtain ⟨S,hS,_,⟨U,hU,hsub⟩,h⟩ := hi
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp hU
  refine ⟨V,ho,hv,?_⟩
  filter_upwards [eventually_gt_atTop 0,ht.eventually hS] with m hm hs hmem
  rw [magneticOrbit,Real.exp_neg,Real.exp_log (Nat.cast_pos.mpr hm)] at hmem
  rw [← Real.dist_eq]
  exact (h _ ⟨hs,hsub (hV hmem)⟩).le

theorem local_response (P : Protocol ν p) (μ : FieldLaw)
    (hr : r < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r)
    (hd : 0 < δ) (α : ℝ) (ha : |α| ≤ 1) :
    ∃ V : Set LawProfile, IsOpen V ∧ lawProfile μ ∈ V ∧
      ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ V →
        ∀ W : Allowed P s, |response W n f α - reading μ (α • f)| ≤ δ := by
  obtain ⟨V,ho,hv,h⟩ := neighborhood ν p μ (α • f) (half_pos hd)
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  refine ⟨V,ho,hv,?_⟩
  filter_upwards [eventually_ge_atTop M,uniform P hr hf (half_pos hd)] with n hn hu s hmem W
  have hh := hM _ (hn.trans (Nat.le_mul_of_pos_left _ W.pos)) hmem
  exact (abs_sub_le _ _ _).trans ((add_le_add (hu s W α ha) hh).trans_eq (add_halves δ))

theorem stable (hs : StableOn (magneticOrbit ν p) G) (hg : G ⊆ clusterSet (magneticOrbit ν p))
    (hx : x ∈ G) (hp : HasCompactSupport ⇑p.test) :
    ∃ c > 0, ∀ ε ρ : ℝ, 0 < ε → 0 < ρ → ∃ (f : RealTest) (q : ℝ),
      HasCompactSupport ⇑f ∧ tsupport ⇑f ⊆ Metric.ball 0 ρ ∧
      ∀ P : Protocol ν p, ∃ V : Set LawProfile, IsOpen V ∧ x ∈ V ∧
        ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ V →
          ∀ W : Allowed P s, |response W n f 1 - q| ≤ ε ∧
            ∀ α β : ℝ, α ∈ Set.Icc (1/2) 2 → β ∈ Set.Icc (1/2) 2 → α ≤ β →
              c*(β-α) ≤ response W n f β - response W n f α := by
  obtain ⟨a,μ,hμ,rfl⟩ := mem_clusterSet_magneticOrbit_iff.mp (hg hx)
  let d := reading μ p.test - reading μ ((1/2:ℝ) • p.test)
  have hd : 0 < d := gap (IsingI.mixed_moments_converge ν p a μ hμ).2
  refine ⟨d/128,by positivity,?_⟩
  intro ε ρ he hr
  obtain ⟨f,r,hr',hr'',hf,h⟩ := small_test (fixed_of_stable hs ⟨a,hμ⟩ hx) hp hr
  refine ⟨f,reading μ p.test,
    (isCompact_closedBall (0 : Point 2) r).of_isClosed_subset (isClosed_tsupport _) hf,
    hf.trans (Metric.closedBall_subset_ball hr'),?_⟩
  intro P
  let δ := min ε (d/4)
  have hδ : 0 < δ := lt_min he (by positivity)
  obtain ⟨U,ho,hu,h₁⟩ := local_response P μ hr'' hf hδ 1 (by norm_num)
  obtain ⟨V,hv,hm,h₂⟩ := local_response P μ hr'' hf hδ (1/2) (by norm_num)
  refine ⟨U ∩ V,ho.inter hv,⟨hu,hm⟩,?_⟩
  filter_upwards [h₁,h₂] with n hn hn' s hx W
  have h₃ := hn s hx.1 W
  have h₄ := hn' s hx.2 W
  rw [h 1,one_smul] at h₃
  rw [h (1/2)] at h₄
  refine ⟨h₃.trans (min_le_left _ _),?_⟩
  intro α β ha hb hab
  rw [mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hab))
    (response_lower W n f ha hb hab)
  have hδ' : δ ≤ d/4 := min_le_right _ _
  unfold d at hδ' ⊢
  linarith only [(abs_le.mp h₃).1,(abs_le.mp h₄).2,hδ']

end UniqueCFT.Report.Probe
end
