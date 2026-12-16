module

public import UniqueCFT.Geometry.Pulse.SliceLine
public import UniqueCFT.Geometry.Pulse.TubeSection

/-! On the graph of a moving arm, every point strictly outside the
projected tube has an open neighborhood spacelike to the whole tube.
At zero projected margin the point belongs to an actual tube edge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.TubeGraph

open Wedge Set

variable {f : Slice} {R L : ℝ} {right : Bool} {b c : ℝ → ℝ} {q : Point}
    (h : TubeGraph f R L right b c) (hR : 0 < R) (hL : 0 ≤ L)
    (hb : Continuous b) (hb₀ : b 0 = 0)

include h hR hL hb hb₀

theorem outside_patch (hq : q ∈ f.graph) (hm : tubeMargin R L right b q.2 < 0) :
    ∃ U : Set Point, IsOpen U ∧ q ∈ U ∧
      ∀ x ∈ sweptTube R L right b c, ∀ y ∈ U, spacelike x y := by
  let V := {x : Point | tubeMargin R L right b x.2 < 0}
  have ho : IsOpen V :=
    isOpen_lt ((continuous_tubeMargin _ _ _ _).comp continuous_snd) continuous_const
  let W := {x : Point | 0 < tubeMargin R L right b x.2}
  have hd : Disjoint W V := disjoint_left.mpr fun z hx hy =>
    lt_asymm (show 0 < tubeMargin R L right b z.2 from hx) (show tubeMargin R L right b z.2 < 0 from hy)
  refine ⟨_, f.open_causal ho, f.graph_mem_causal hq hm, ?_⟩
  intro x hx y hy
  exact f.spacelike_of_disjoint hd (fun _ hz hn => h.causal hR hL hb hb₀ hx hz hn) hy

theorem on_edge (hq : q ∈ f.graph) (hm : tubeMargin R L right b q.2 = 0) :
    q ∈ tubeEdge R L right b c := by
  obtain ⟨z,hz,he⟩ := tubeMargin_edge (c := c) hL hR.le hb hb₀ _ hm
  have hqz : q = z := by
    by_contra hn
    have hh := f.separate hq (h.edge hR.le hL hz) hn
    simp [spacelike,he] at hh
  exact hqz.symm ▸ hz

/-- Outside the initial circle and the final semicircle only open
lateral arcs can contribute to the seam. -/
theorem side_contact (hc₀ : c 0 = 0) (hq : q ∈ f.graph)
    (hm : tubeMargin R L right b q.2 = 0)
    (hi : ∀ i, ∀ u ∈ Icc (-R) R, q ≠ rim R i u)
    (he : ∀ u ∈ Icc (-R) R, q ≠ cap R right L (b L) (c L) u) :
    ∃ a ∈ Ioo 0 L, ∃ u : ℝ, (u = R ∨ u = -R) ∧ q = cap R right a (b a) (c a) u := by
  rcases h.on_edge hR hL hb hb₀ hq hm with
    ((⟨u,hu,huq⟩|⟨u,hu,huq⟩)|⟨⟨u,a⟩,⟨hu,ha⟩,huq⟩)
  · exact (hi _ _ hu huq.symm).elim
  · exact (he _ hu huq.symm).elim
  · change a ∈ Icc 0 L at ha
    change cap R right a (b a) (c a) u = q at huq
    have hv := abs_le.mp (side_abs hR.le hu).le
    rcases ha.1.eq_or_lt with h₀ | h₀
    · subst a
      exact (hi right _ hv (by simpa [hb₀,hc₀,cap,rim] using huq.symm)).elim
    rcases ha.2.eq_or_lt with h₁ | h₁
    · subst a
      exact (he _ hv huq.symm).elim
    exact ⟨a,⟨h₀,h₁⟩,u,(abs_eq hR.le).mp (side_abs hR.le hu),huq.symm⟩

end UniqueCFT.Geometry.Pulse.TubeGraph
end
