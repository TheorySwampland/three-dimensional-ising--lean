module

public import UniqueCFT.Analysis.Rigidity.Newton.Extract
public import UniqueCFT.Analysis.Rigidity.Newton.CoverNear
public import UniqueCFT.Analysis.Rigidity.Newton.TrackRecenter
public import UniqueCFT.Analysis.Rigidity.Newton.NearestRadial

/-! Choosing all four angular families at a common observed
parameter. A compact interval of slopes permits the radial identity
and analyticity to be moved to nearby base points before selection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {a : E} {w : (E × ℝ) × ℝ → ℝ} {n : ℕ}

def Resolves (A : Set E) : Prop :=
  ∀ {a : E} {f : (E × ℝ) × ℝ → ℝ}, a ∈ A →
    (∀ᶠ y in 𝓝 a, y ∈ A → Detects A y) →
    (∀ u ∈ Icc (-1:ℝ) 1, AnalyticAt ℝ f ((a,0),u)) →
    f ((a,0),-1) ≠ 0 → f ((a,0),1) ≠ 0 →
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ Nonempty (Targets f y (-1) 1)

omit [NormedSpace ℝ E] in
theorem frequent_chain {P Q : E → Prop} (h : ∃ᶠ x in 𝓝 a, P x)
    (he : ∀ᶠ x in 𝓝 a, P x → ∃ᶠ y in 𝓝 x, Q y) : ∃ᶠ y in 𝓝 a, Q y := by
  rw [frequently_iff_forall_eventually_exists_and]
  intro R hR
  obtain ⟨x,hx,hh,hr⟩ := (h.and_eventually (he.and (eventually_eventually_nhds.mpr hR))).exists
  exact ((hh hx).and_eventually hr).exists

theorem Prepared.select (p : Prepared w a n) (hr : Resolves A)
    (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y) :
    ∀ᶠ y in 𝓝 a, y ∈ A → ∃ᶠ z in 𝓝 y, z ∈ A ∧ Nonempty (Targets w z (-1) 1) := by
  obtain ⟨f,hf,hl,hu,he⟩ := p
  have ht : Tendsto (fun y : E => (y,(0:ℝ))) (𝓝 a) (𝓝 (a,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have ha : ∀ᶠ y in 𝓝 a, ∀ u ∈ Icc (-1:ℝ) 1, AnalyticAt ℝ f ((y,0),u) :=
    ht.eventually (isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun z u => AnalyticAt ℝ f (z,u)) fun u _ => (hf u).eventually_analyticAt)
  have hi : ∀ᶠ y in 𝓝 a, ∀ u ∈ Icc (-1:ℝ) 1,
      ∀ᶠ x in 𝓝 ((y,(0:ℝ)),u), w x = x.1.2^n*f x :=
    ht.eventually (isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun z u => ∀ᶠ x in 𝓝 (z,u), w x = x.1.2^n*f x)
      fun u _ => eventually_eventually_nhds.mpr (he u))
  have hn (u : ℝ) (h : f ((a,0),u) ≠ 0) : ∀ᶠ y in 𝓝 a, f ((y,0),u) ≠ 0 :=
    (ht.prodMk_nhds tendsto_const_nhds).eventually ((hf u).continuousAt.eventually_ne h)
  filter_upwards [ha,eventually_eventually_nhds.mpr hd,eventually_eventually_nhds.mpr hi,
    hn _ hl,hn _ hu] with y hy hd' hi' hl' hu' hm
  apply ((hr hm hd' hy hl' hu').and_eventually hi').mono
  rintro z ⟨⟨hz,⟨q⟩⟩,he'⟩
  exact ⟨hz,q.radial n he'⟩

theorem choose_all (w : Sector → (E × ℝ) × ℝ → ℝ) (hp : ∀ i, Prepared (w i) a n)
    (hr : Resolves A) (ha : a ∈ A) (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ Nonempty (∀ i, Targets (w i) y (-1) 1) := by
  have h := frequent_all (P := fun i z => Nonempty (Targets (w i) z (-1) 1))
    Finset.univ ha (fun _ _ _ ⟨p⟩ => p.recenter.mono fun _ h => ⟨h.choose⟩)
    (fun i _ => (hp i).select hr hd)
  exact h.mono fun _ hy => ⟨hy.1,⟨fun i => Classical.choice (hy.2 i (Finset.mem_univ _))⟩⟩

end UniqueCFT.Rigidity.Newton
end
