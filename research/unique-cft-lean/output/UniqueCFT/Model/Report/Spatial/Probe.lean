module

public import UniqueCFT.Model.Report.ProbeLocal
public import UniqueCFT.Lattice.Report.Spatial.Action
import IsingI.Moments
import Mathlib.Tactic.Linarith

/-! Shrinking the normalization test preserves all its spatial
symmetries, so the same probe works throughout a local chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.Action

open Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Selection Probe Coupling
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {G : Set LawProfile}
    {x : LawProfile} {ρ : ℝ} {J : Type} [Group J] [Fintype J]
    (D : Action J) (hD : ∀ j, (D.motion j).rigid.pull p.test = p.test)

include hD in
theorem shrunk_invariant (μ : FieldLaw) {t : ℝ} (ht : 0 < t) (j : J) :
    (D.motion j).rigid.pull (shrunk μ p t ht) = shrunk μ p t ht := by
  rw [shrunk,map_smul]
  congr 1
  refine SchwartzMap.ext fun z => ?_
  rw [Rigid.pull_apply]
  change p.test (t • (D.motion j).rigid.motion z) = p.test (t • z)
  rw [← (D.motion j).map_smul,← Rigid.pull_apply,hD]

include hD in
private theorem small_invariant (h : IsFixedTangent p μ) (hp : HasCompactSupport ⇑p.test)
    (hr : 0 < ρ) :
    ∃ (f : RealTest) (r : ℝ), r < ρ ∧ r < 1/2 ∧
      tsupport ⇑f ⊆ Metric.closedBall 0 r ∧
      (∀ j, (D.motion j).rigid.pull f = f) ∧ ∀ c : ℝ, reading μ (c • f) = reading μ (c • p.test) := by
  obtain ⟨R,hR⟩ := hp.isCompact.isBounded.subset_closedBall 0
  obtain ⟨r,hr',hi⟩ := exists_between (lt_min hr (by norm_num : (0:ℝ) < 1/2))
  let t := (max R 0 + 1)/r
  have ht : 0 < t := div_pos (add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos) hr'
  refine ⟨shrunk μ p t ht,r,hi.trans_le (min_le_left _ _),hi.trans_le (min_le_right _ _),
    ?_,D.shrunk_invariant hD μ ht,reading_shrunk h ht⟩
  have htr : R ≤ t*r := by
    unfold t
    rw [div_mul_cancel₀ _ hr'.ne']
    exact (le_max_left _ _).trans (le_add_of_nonneg_right one_pos.le)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hu : p.test (t • x) ≠ 0 := by
    intro he
    apply hx
    unfold shrunk
    rw [smul_apply,smul_eq_mul]
    exact mul_eq_zero_of_right _ he
  have hh := hR (subset_tsupport _ hu)
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hh
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_mul_le_mul_left (hh.trans htr) ht

include hD in
theorem probe (hs : StableOn (magneticOrbit ν p) G) (hg : G ⊆ clusterSet (magneticOrbit ν p))
    (hx : x ∈ G) (hp : HasCompactSupport ⇑p.test) :
    ∃ c > 0, ∀ ε ρ : ℝ, 0 < ε → 0 < ρ → ∃ (f : RealTest) (q : ℝ),
      HasCompactSupport ⇑f ∧ tsupport ⇑f ⊆ Metric.ball 0 ρ ∧
      (∀ j, (D.motion j).rigid.pull f = f) ∧ ∀ P : Protocol ν p, ∃ V : Set LawProfile, IsOpen V ∧ x ∈ V ∧
        ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ V →
          ∀ W : Allowed P s, |response W n f 1 - q| ≤ ε ∧
            ∀ α β : ℝ, α ∈ Set.Icc (1/2) 2 → β ∈ Set.Icc (1/2) 2 → α ≤ β →
              c*(β-α) ≤ response W n f β - response W n f α := by
  obtain ⟨a,μ,hμ,rfl⟩ := mem_clusterSet_magneticOrbit_iff.mp (hg hx)
  let d := reading μ p.test - reading μ ((1/2:ℝ) • p.test)
  have hd : 0 < d := gap (IsingI.mixed_moments_converge ν p a μ hμ).2
  refine ⟨d/128,by positivity,?_⟩
  intro ε ρ he hr
  obtain ⟨f,r,hr',hr'',hf,hi,h⟩ := D.small_invariant hD (fixed_of_stable hs ⟨a,hμ⟩ hx) hp hr
  refine ⟨f,reading μ p.test,
    (isCompact_closedBall (0 : Point 2) r).of_isClosed_subset (isClosed_tsupport _) hf,
    hf.trans (Metric.closedBall_subset_ball hr'),hi,?_⟩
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

end UniqueCFT.Report.Spatial.Action
end
