module

public import UniqueCFT.Analysis.Rigidity.DetectParameter

/-! For finitely many analytic families of one variable, a single
nearby observed parameter suffices to resolve all leading orders.
Each resolved power and its nonvanishing factor persist on a relative
neighborhood of the new parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {a : E} {g : E × ℝ → ℝ}

def Settled (g : E × ℝ → ℝ) (a : E) : Prop :=
  (∀ᶠ x in 𝓝 (a,(0:ℝ)), g x = 0) ∨
    ∃ (n : ℕ) (u : E × ℝ → ℝ), AnalyticAt ℝ u (a,0) ∧ u (a,0) ≠ 0 ∧
      ∀ᶠ x in 𝓝 (a,(0:ℝ)), g x = x.2^n*u x

theorem Settled.near (h : Settled g a) : ∀ᶠ y in 𝓝 a, Settled g y := by
  have ht : Tendsto (fun y : E => (y,(0:ℝ))) (𝓝 a) (𝓝 (a,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  rcases h with hz | ⟨n,u,hu,hn,he⟩
  · exact (ht.eventually (eventually_eventually_nhds.mpr hz)).mono fun _ hy => Or.inl hy
  filter_upwards [ht.eventually hu.eventually_analyticAt,
    ht.eventually (hu.continuousAt.eventually_ne hn),
    ht.eventually (eventually_eventually_nhds.mpr he)] with y ha hn he
  exact Or.inr ⟨n,u,ha,hn,he⟩

theorem Detects.settled (h : Detects A a) (ha : a ∈ A) (hg : AnalyticAt ℝ g (a,0)) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ Settled g y := by
  rcases h.factor hg with hz | ⟨n,u,hu,he,hf⟩
  · exact frequently_nhds_iff.mpr (fun _ hx _ => ⟨a,hx,ha,Or.inl hz⟩)
  have ht : Tendsto (fun y : E => (y,(0:ℝ))) (𝓝 a) (𝓝 (a,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  apply (hf.and_eventually (ht.eventually (hu.eventually_analyticAt.and
    (eventually_eventually_nhds.mpr he)))).mono
  exact fun _ ⟨⟨hy,hn⟩,ha,h⟩ => ⟨hy,Or.inr ⟨n,u,ha,hn,h⟩⟩

theorem Detects.finite {ι : Type*} (s : Finset ι) (ha : a ∈ A)
    (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y)
    {f : ι → E × ℝ → ℝ} (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) (a,0)) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ ∀ i ∈ s, Settled (f i) y := by
  induction s using Finset.induction_on with
  | empty => exact frequently_nhds_iff.mpr fun _ hx _ => ⟨a,hx,ha,by simp⟩
  | @insert i s _ ih =>
    have hu := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have ht : Tendsto (fun y : E => (y,(0:ℝ))) (𝓝 a) (𝓝 (a,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hi := ht.eventually (hf i (Finset.mem_insert_self i s)).eventually_analyticAt
    rw [frequently_iff_forall_eventually_exists_and]
    intro P hP
    obtain ⟨y,⟨hy,hs⟩,hd',ha',hP'⟩ := (hu.and_eventually
      (hd.and (hi.and (eventually_eventually_nhds.mpr hP)))).exists
    have hb : ∀ᶠ z in 𝓝 y, ∀ j ∈ s, Settled (f j) z :=
      (eventually_all_finset s).mpr fun j hj => (hs j hj).near
    obtain ⟨z,⟨hz,hj⟩,h',hP''⟩ := (((hd' hy).settled hy ha').and_eventually
      (hb.and hP')).exists
    refine ⟨z,⟨hz,?_⟩,hP''⟩
    intro j hm
    rcases Finset.mem_insert.mp hm with rfl | hs'
    · exact hj
    exact h' j hs'

end UniqueCFT.Rigidity
end
