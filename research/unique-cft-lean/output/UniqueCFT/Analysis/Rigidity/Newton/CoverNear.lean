module

public import UniqueCFT.Analysis.Rigidity.Newton.Pattern
public import UniqueCFT.Analysis.Rigidity.Newton.TrackBranch
import Mathlib.Tactic.Linarith

/-! An angular family of tracks can be used at any sufficiently
nearby center, without altering the set of tracks or the degree. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {b : Track E} {L U : ℝ} {m : ℕ} {f : (E × ℝ) × ℝ → ℝ}


theorem Branch.stable (h : Branch b a) (hi : b (a,0) ∈ Ioo L U) :
    ∀ᶠ y in 𝓝 a, b (y,0) ∈ Ioo L U := by
  obtain ⟨d,hd,h⟩ := h
  have ht : Tendsto (fun y : E => (y,(0:ℝ))) (𝓝 a) (𝓝 (a,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he := h.continuousAt.tendsto.comp ht
  simp only [Function.comp_def,zero_pow hd.ne'] at he
  exact he.eventually (Ioo_mem_nhds hi.1 hi.2)

theorem Pattern.near (p : Pattern f a L U m) :
    ∀ᶠ y in 𝓝 a, ∃ q : Pattern f y L U m, q.B = p.B := by
  obtain ⟨C,hC,δ,hδ,hp⟩ := p.estimates
  have hb := (eventually_all_finset p.B).mpr fun b h => (p.branch b h).near
  have hi := (eventually_all_finset p.B).mpr fun b h => (p.branch b h).stable (p.inside b h)
  filter_upwards [hb,hi,ball_mem_nhds a (half_pos hδ)] with y hy hi hd
  have hs : ball y (δ/2) ⊆ ball a δ := by
    intro z hz
    exact mem_ball.mpr ((dist_triangle _ y _).trans_lt (by
      linarith only [mem_ball.mp hz,mem_ball.mp hd]))
  refine ⟨⟨p.B,hy,hi,C,hC,δ/2,half_pos hδ,?_⟩,rfl⟩
  intro z hz r hr u hu
  obtain ⟨he,ht⟩ := hp z (hs hz) r ⟨hr.1,hr.2.trans (half_le_self hδ.le)⟩ u hu
  exact ⟨he,fun z hz => ht z (hs hz)⟩

omit [NormedSpace ℝ E] in
theorem frequent_all {A : Set E} {ι : Type*} {P : ι → E → Prop}
    (s : Finset ι) (ha : a ∈ A)
    (ho : ∀ i ∈ s, ∀ y : E, P i y → ∀ᶠ z in 𝓝 y, P i z)
    (hl : ∀ i ∈ s, ∀ᶠ y in 𝓝 a, y ∈ A → ∃ᶠ z in 𝓝 y, z ∈ A ∧ P i z) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ ∀ i ∈ s, P i y := by
  induction s using Finset.induction_on with
  | empty => exact frequently_nhds_iff.mpr fun _ h _ => ⟨a,h,ha,by simp⟩
  | @insert i s _ ih =>
    have hu := ih (fun j hj => ho j (Finset.mem_insert_of_mem hj))
      (fun j hj => hl j (Finset.mem_insert_of_mem hj))
    rw [frequently_iff_forall_eventually_exists_and]
    intro Q hQ
    obtain ⟨y,⟨hy,hs⟩,hi,hQ'⟩ := (hu.and_eventually
      ((hl i (Finset.mem_insert_self _ _)).and (eventually_eventually_nhds.mpr hQ))).exists
    have hb := (eventually_all_finset s).mpr fun j hj =>
      ho j (Finset.mem_insert_of_mem hj) y (hs j hj)
    obtain ⟨z,⟨hz,hj⟩,h',hQ''⟩ := ((hi hy).and_eventually (hb.and hQ')).exists
    refine ⟨z,⟨hz,?_⟩,hQ''⟩
    intro j hm
    rcases Finset.mem_insert.mp hm with rfl | hs'
    · exact hj
    exact h' j hs'

end UniqueCFT.Rigidity.Newton
end
