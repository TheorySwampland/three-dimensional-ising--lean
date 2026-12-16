module

public import UniqueCFT.Lattice.Loop.Splice.Inward.TightShape
import Mathlib.Tactic.Linarith

/-!
Inside the central box the filled shapes differ from the original
measurements only on the disk and apron seams. Outside it an enabled
wing already has the complete circular profile. Taking interiors
therefore preserves the closure of the measured trial.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Metric Curve Narrow Anchor

variable {p : Track} {z : ℂ} {A : Set Bool} {i : Bool}

private theorem outer_selected (hz : z ∈ p.solid A) (hx : p.ρ/2 ≤ |z.re|) :
    z ∈ p.selected A := by
  obtain ⟨i,he⟩ : ∃ i, orient i z.re = |z.re| := by
    rcases le_total 0 z.re with ht|ht
    · exact ⟨false,(abs_of_nonneg ht).symm⟩
    exact ⟨true,(abs_of_nonpos ht).symm⟩
  have hi : i ∈ A := by
    by_contra hn
    have hh := hz.2.1 i
    rw [he,limWidth,ite_eq_right hn] at hh
    exact hh.not_ge hx
  refine Or.inr (mem_iUnion₂.mpr ⟨i,hi,⟨⟨hz.1,?_,?_,Or.inl (hx.trans_eq he.symm)⟩,hz.2.2.1⟩⟩)
  · rw [he]
    exact (half_pos p.size).trans_le hx
  rw [he]
  exact solid_x hz

private theorem active_selected (hz : z ∈ p.solid A) (hx : |z.re| < p.ρ/2)
    (ht : dist z (-pole p.s) < p.s) (hi : 0 < orient i z.re) (ha : z ∈ p.addition i) :
    z ∈ p.selected A := by
  have hA : i ∈ A := by
    rcases hz.2.2.2 i with h|h|h
    · exact h
    · exact (h.not_ge hi.le).elim
    rw [fitsDisk,p.extra_zero hx.le,add_zero] at h
    exact (h.not_ge (pow_le_pow_left₀ dist_nonneg ht.le 2)).elim
  have hu := ((le_abs_self _).trans_eq (abs_orient i z.re)).trans_lt (solid_x hz)
  exact Or.inr (mem_iUnion₂.mpr ⟨i,hA,p.tight_center _ ⟨hz.1,hi,hu,Or.inr ha⟩ hx⟩)

private theorem central_selected (hz : z ∈ p.solid A) (hx : |z.re| < p.ρ/2)
    (hr : z ∉ sphere (pole p.r) p.r) (hs : z ∉ sphere (-pole p.s) p.s) :
    z ∈ p.selected A := by
  have hi (j : Bool) : Vertical.radius p j < dist z (Vertical.focus p j) := by
    have he := hz.2.2.1 j
    rw [fitsDisk,p.extra_zero hx.le,add_zero] at he
    exact (sq_lt_sq₀ (Vertical.radius_pos _ _).le dist_nonneg).mp he
  rcases lt_or_gt_of_ne (mt mem_sphere.mpr hr) with h|h
  · exact Or.inl ⟨Or.inl h,hx,hz.1,hi true⟩
  have hp := p.between_arcs hx hz.1 h (hi false)
  rcases lt_or_gt_of_ne (mt mem_sphere.mpr hs) with hl|hl
  · have hn : z ∉ closure (apron p.s p.d) := by
      have he : closure (apron p.s p.d) ⊆ (ball (-pole p.s) p.s)ᶜ :=
        closure_minimal (fun _ hh he => hh.2 (ball_subset_closedBall he)) isOpen_ball.isClosed_compl
      exact fun hh => he hh hl
    rcases hp with h₁|h₂
    · exact active_selected (i := false) hz hx hl (p.front_size h₁).1 ⟨h₁,hn⟩
    exact active_selected (i := true) hz hx hl
      (neg_pos.mpr (p.trail_side h₂ (p.central_axis ⟨hx,hz.1⟩))) ⟨h₂,hn⟩
  have hb : ‖z‖ < p.d :=
    (Complex.norm_le_abs_re_add_abs_im z).trans_lt (by linarith only [hx,hz.1,p.size,p.tiny])
  have ha : z ∈ apron p.s p.d := ⟨mem_ball_zero_iff.mpr hb,not_le.mpr hl⟩
  exact Or.inl ⟨Or.inr ⟨hp,ha⟩,hx,hz.1,hi true⟩

theorem solid_loss (p : Track) (A : Set Bool) :
    CurveCover (p.solid A \ p.selected A) := by
  apply ((CurveCover.sphere (pole p.r) p.r).union (CurveCover.sphere (-pole p.s) p.s)).mono
  intro z hz
  by_contra hn
  apply hz.2
  rcases lt_or_ge |z.re| (p.ρ/2) with hx|hx
  · exact central_selected hz.1 hx (fun hh => hn (Or.inl hh)) (fun hh => hn (Or.inr hh))
  exact outer_selected hz.1 hx

theorem selected_loss (p : Track) (A : Set Bool) :
    CurveCover (p.selected A \ p.opened A) := by
  apply (p.core_off.small.union ((p.tight_off false).small.union (p.tight_off true).small)).mono
  intro z hz
  rcases hz.1 with he|he
  · exact Or.inl ⟨he,fun ht => hz.2 (Or.inl ht)⟩
  obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp he
  have h : z ∈ p.tight i \ interior (p.tight i) :=
    ⟨hz',fun ht => hz.2 (Or.inr (mem_iUnion₂.mpr ⟨i,hi,ht⟩))⟩
  cases i
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr h)

theorem solid_seam (p : Track) (A : Set Bool) :
    CurveCover (p.solid A \ p.opened A) := by
  apply ((p.solid_loss A).union (p.selected_loss A)).mono
  intro z hz
  by_cases he : z ∈ p.selected A
  · exact Or.inr ⟨he,hz.2⟩
  exact Or.inl ⟨hz.1,he⟩

theorem opened_solid (p : Track) (A : Set Bool) : p.opened A ⊆ p.solid A :=
  (p.opened_selected A).trans (p.selected_solid A)

theorem solid_closure (p : Track) (A : Set Bool) : closure (p.solid A) = closure (p.opened A) := by
  refine Subset.antisymm ((closure_without_seam (p.solid_open A) (p.solid_seam A)).trans
    (closure_mono ?_)) (closure_mono (p.opened_solid A))
  exact fun _ hz => by_contra fun hn => hz.2 ⟨hz.1,hn⟩

theorem selected_closure (p : Track) (A : Set Bool) :
    closure (p.selected A) = closure (p.opened A) :=
  Subset.antisymm ((closure_mono (p.selected_solid A)).trans_eq (p.solid_closure A))
    (closure_mono (p.opened_selected A))

theorem tight_trial_closure (p : Track) :
    closure (p.tight false ∪ p.core ∪ p.tight true) =
      closure (interior (p.tight false) ∪ interior p.core ∪ interior (p.tight true)) := by
  have he (F : Bool → Set ℂ) : (⋃ i ∈ (univ : Set Bool), F i) = F false ∪ F true := by
    ext
    simp only [mem_iUnion,Bool.exists_bool,mem_union,exists_prop,mem_univ,true_and]
  have hh := p.selected_closure univ
  rw [selected,opened,he,he,← union_assoc,← union_assoc,union_comm p.core,
    union_comm (interior p.core)] at hh
  exact hh

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
