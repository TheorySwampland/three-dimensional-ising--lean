module

public import UniqueCFT.Analysis.Rigidity.Newton.Regular
public import UniqueCFT.Analysis.Rigidity.Newton.Tracks
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-! Angular interpolation in a regular family. The maximum of the
lower affine bounds and the minimum of the upper ones bracket every
admissible angle. Projecting the initial angle onto this interval
gives the identity at equal parameters, also at colliding tracks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric

variable {E : Type*} [NormedAddCommGroup E]

def Domain (a : E) (r : ℝ) (u : E × ℝ) : Prop := u.1 ∈ ball a r ∧ u.2 ∈ Ioc (0:ℝ) r

namespace Regular

variable {B : Finset (Track E)} {a : E} {r K : ℝ} (h : Regular B a r K)
    {u v : E × ℝ} {x : ℝ} {β γ : Track E}

include h in
theorem nonempty : B.Nonempty := ⟨_,h.bottom⟩

def lower (u v : E × ℝ) (x : ℝ) : ℝ :=
  B.sup' h.nonempty (fun β => β v - K*max (β u-x) 0)

def upper (u v : E × ℝ) (x : ℝ) : ℝ :=
  B.inf' h.nonempty (fun β => β v + K*max (x-β u) 0)

def map (u v : E × ℝ) (x : ℝ) : ℝ :=
  max (h.lower u v x) (min x (h.upper u v x))

include h

theorem track_order (hu : Domain a r u) (hv : Domain a r v) (hl : v.2 ≤ u.2)
    (hb : β ∈ B) (hg : γ ∈ B) (he : β u ≤ γ u) :
    β v ≤ γ v ∧ γ v - β v ≤ K*(γ u - β u) :=
  h.order β hb γ hg _ hu.1 _ hv.1 _ hu.2 _ hv.2 hl he

theorem interpolation (hu : Domain a r u) (hv : Domain a r v) (hl : v.2 ≤ u.2)
    (x : ℝ) : h.lower u v x ≤ h.upper u v x := by
  apply Finset.sup'_le
  intro β hb
  apply Finset.le_inf'
  intro γ hg
  have hk := zero_le_one.trans h.one
  rcases le_total (β u) (γ u) with he|he
  · have hs := (h.track_order hu hv hl hb hg he).1
    exact (sub_le_self _ (mul_nonneg hk (le_max_right _ _))).trans
      (hs.trans (le_add_of_nonneg_right (mul_nonneg hk (le_max_right _ _))))
  have hs := (h.track_order hu hv hl hg hb he).2
  linarith only [hs,mul_le_mul_of_nonneg_left (le_max_left (β u-x) 0) hk,
    mul_le_mul_of_nonneg_left (le_max_left (x-γ u) 0) hk]

theorem map_bounds (hu : Domain a r u) (hv : Domain a r v) (hl : v.2 ≤ u.2)
    (x : ℝ) (hb : β ∈ B) :
    β v-K*max (β u-x) 0 ≤ h.map u v x ∧
      h.map u v x ≤ β v+K*max (x-β u) 0 := by
  have hs : β v-K*max (β u-x) 0 ≤ h.lower u v x :=
    Finset.le_sup' (f := fun β => β v-K*max (β u-x) 0) hb
  have ht : h.upper u v x ≤ β v+K*max (x-β u) 0 :=
    Finset.inf'_le (f := fun β => β v+K*max (x-β u) 0) hb
  exact ⟨hs.trans (le_max_left _ _),(max_le (h.interpolation hu hv hl x)
    (min_le_right _ _)).trans ht⟩

theorem map_track_all (hu : Domain a r u) (hv : Domain a r v) (hl : v.2 ≤ u.2)
    (x : ℝ) (hb : β ∈ B) : |h.map u v x-β v| ≤ K*|x-β u| := by
  obtain ⟨hs,ht⟩ := h.map_bounds hu hv hl x hb
  have hk := zero_le_one.trans h.one
  have h₁ : max (β u-x) 0 ≤ |x-β u| := by
    rw [abs_sub_comm]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have h₂ : max (x-β u) 0 ≤ |x-β u| := max_le (le_abs_self _) (abs_nonneg _)
  rw [abs_le]
  constructor
  · linarith only [hs,mul_le_mul_of_nonneg_left h₁ hk]
  linarith only [ht,mul_le_mul_of_nonneg_left h₂ hk]

theorem map_track (hu : Domain a r u) (hv : Domain a r v) (hl : v.2 ≤ u.2)
    (_hx : x ∈ Icc (-1:ℝ) 1) (hb : β ∈ B) :
    |h.map u v x-β v| ≤ K*|x-β u| := h.map_track_all hu hv hl x hb

theorem map_at_track (hu : Domain a r u) (hv : Domain a r v) (hl : v.2 ≤ u.2)
    (hb : β ∈ B) : h.map u v (β u) = β v := by
  have hi := h.map_track_all hu hv hl (β u) hb
  rw [sub_self,abs_zero,mul_zero] at hi
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)

theorem map_left (hu : Domain a r u) (hv : Domain a r v) (hl : v.2 ≤ u.2) :
    h.map u v (-1) = -1 := h.map_at_track (β := fun _ => (-1:ℝ)) hu hv hl h.bottom

theorem map_right (hu : Domain a r u) (hv : Domain a r v) (hl : v.2 ≤ u.2) :
    h.map u v 1 = 1 := h.map_at_track (β := fun _ => (1:ℝ)) hu hv hl h.top

theorem map_mem (hu : Domain a r u) (hv : Domain a r v) (hl : v.2 ≤ u.2)
    (hx : x ∈ Icc (-1:ℝ) 1) : h.map u v x ∈ Icc (-1:ℝ) 1 := by
  have hs := (h.map_bounds hu hv hl x h.bottom).1
  have ht := (h.map_bounds hu hv hl x h.top).2
  rw [max_eq_right (sub_nonpos.mpr hx.1),mul_zero,sub_zero] at hs
  rw [max_eq_right (sub_nonpos.mpr hx.2),mul_zero,add_zero] at ht
  exact ⟨hs,ht⟩

theorem map_id (u : E × ℝ) (x : ℝ) : h.map u u x = x := by
  have hs : h.lower u u x ≤ x := by
    apply Finset.sup'_le
    intro β _
    exact sub_le_comm.mp ((le_max_left _ _).trans
      (le_mul_of_one_le_left (le_max_right _ _) h.one))
  have ht : x ≤ h.upper u u x := by
    apply Finset.le_inf'
    intro β _
    exact sub_le_iff_le_add'.mp ((le_max_left _ _).trans
      (le_mul_of_one_le_left (le_max_right _ _) h.one))
  rw [map,min_eq_left ht,max_eq_right hs]

theorem map_self (_hu : Domain a r u) (_hx : x ∈ Icc (-1:ℝ) 1) :
    h.map u u x = x := h.map_id _ _

end Regular
end UniqueCFT.Rigidity.Newton
end
