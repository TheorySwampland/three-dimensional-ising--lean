module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Inside
public import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith

/-! The central box has exactly the closed two-circle profile.
The inner and upper circles are approached from their exteriors.
Points on the old disk and apron seams are filled by density. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Metric Anchor Curve

variable (p : Track) {z : ℂ}

def trial := p.flank false ∪ p.core ∪ p.flank true

def centralBox := {z : ℂ | |z.re| < p.ρ/2 ∧ |z.im| < 4*p.ρ}

theorem central_open : IsOpen p.centralBox :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

theorem trial_bound (hz : z ∈ closure p.trial) : ‖z‖ ≤ 8*p.ρ := by
  refine closure_minimal (s := p.trial) ?_
    (show IsClosed {w : ℂ | ‖w‖ ≤ 8*p.ρ} from isClosed_le continuous_norm continuous_const) hz
  rintro w ((hw|hw)|hw) <;> change ‖w‖ ≤ 8*p.ρ
  · linarith only [p.flank_bound false hw,p.size]
  · linarith only [hw.2.1,hw.2.2.1,Complex.norm_le_abs_re_add_abs_im w,p.size]
  linarith only [p.flank_bound true hw,p.size]

theorem central_axis (hz : z ∈ p.centralBox) : -2*p.ρ ≤ p.axisCut z := by
  have hx := p.inner_across (z := z)
    (by linarith only [(abs_lt.mp hz.1).2,p.inside,p.size])
    (by linarith only [(abs_lt.mp hz.2).1,p.inside,p.size])
  exact le_min (le_min (by linarith only [(abs_lt.mp hz.1).1,p.size])
    (by linarith only [hx,p.size,p.length])) (by linarith only [hz.2,p.inside,p.size])

private theorem near_mem {A S T : Set ℂ} (ho : IsOpen S)
    (hs : z ∈ S) (ht : z ∈ closure T) (hi : S ∩ T ⊆ closure A) :
    z ∈ closure A :=
  closure_minimal hi isClosed_closure (ho.inter_closure ⟨hs,ht⟩)

theorem pocket_filled (hz : z ∈ p.centralBox) (he : z ∈ p.pocket) :
    z ∈ closure p.trial := by
  by_cases ha : z ∈ closure (apron p.s p.d)
  · have hw := original p.rad p.b p.L
    have ho : IsOpen p.pocket := hw.left.union hw.right
    apply near_mem (p.central_open.inter ho) ⟨hz,he⟩ ha
    rintro w ⟨⟨hb,hh⟩,h⟩
    have hl : p.r-p.ρ < dist w (pole p.r) :=
      (sub_lt_self _ p.size).trans (p.pocket_arcs hh).1
    exact subset_closure (Or.inl (Or.inr ⟨Or.inr ⟨hh,h⟩,hb.1,hb.2,hl⟩))
  apply subset_closure
  rcases he with hr|hl
  · have hx : orient false z.re = z.re := rfl
    refine Or.inl (Or.inl ⟨hz.2,?_,?_,Or.inr ⟨hr,ha⟩⟩)
    · rw [hx]
      exact (p.front_size hr).1
    rw [hx]
    linarith only [(abs_lt.mp hz.1).2,p.size]
  have hx : orient true z.re = -z.re := rfl
  refine Or.inr ⟨hz.2,?_,?_,Or.inr ⟨hl,ha⟩⟩
  · rw [hx]
    exact neg_pos.mpr (p.trail_side hl (p.central_axis hz))
  rw [hx]
  linarith only [(abs_lt.mp hz.1).1,p.size]

private theorem closed_outside {r : ℝ} {w : ℂ} (hr : 0 < r) (hz : r ≤ dist z w) :
    z ∈ closure (closedBall w r)ᶜ := by
  rw [closure_compl,interior_closedBall _ hr.ne']
  exact fun h => hz.not_gt (mem_ball.mp h)

theorem central_filled (hz : z ∈ p.centralBox)
    (hu : p.capRadius ≤ dist z (-pole p.capRadius))
    (hl : p.r-p.ρ ≤ dist z (pole p.r)) : z ∈ closure p.trial := by
  rcases lt_trichotomy (dist z (pole p.r)) p.r with ha|ha|ha
  · have hr : 0 < p.r-p.ρ := by linarith only [p.room,p.size]
    apply near_mem (p.central_open.inter (show IsOpen (ball (pole p.r) p.r) from isOpen_ball))
      ⟨hz,mem_ball.mpr ha⟩ (closed_outside hr hl)
    rintro w ⟨⟨hb,hh⟩,ho⟩
    exact subset_closure (Or.inl (Or.inr ⟨Or.inl hh,hb.1,hb.2,lt_of_not_ge
      fun h => ho (mem_closedBall.mpr h)⟩))
  · have he : z ∈ closure (ball (pole p.r) p.r) := by
      rw [closure_ball _ p.rad.ne']
      exact mem_closedBall.mpr ha.le
    have hh : z ∉ closedBall (pole p.r) (p.r-p.ρ) := by
      rw [mem_closedBall,ha]
      exact (sub_lt_self _ p.size).not_ge
    apply near_mem (p.central_open.sdiff isClosed_closedBall) ⟨hz,hh⟩ he
    rintro w ⟨⟨hb,ho⟩,hw⟩
    exact subset_closure (Or.inl (Or.inr ⟨Or.inl hw,hb.1,hb.2,lt_of_not_ge
      fun h => ho (mem_closedBall.mpr h)⟩))
  have hh : z ∉ closedBall (pole p.r) p.r := fun h => ha.not_ge (mem_closedBall.mp h)
  apply near_mem (p.central_open.sdiff isClosed_closedBall) ⟨hz,hh⟩
    (closed_outside p.cap_pos hu)
  rintro w ⟨⟨hb,ho⟩,hw⟩
  exact p.pocket_filled hb (p.between_arcs hb.1 hb.2
    (lt_of_not_ge fun h => ho (mem_closedBall.mpr h))
    (lt_of_not_ge fun h => hw (mem_closedBall.mpr h)))

theorem trial_locality (z : ℂ) (hx : |z.re| ≤ p.ρ/4) :
    z ∈ closure p.trial ↔ |z.im| ≤ 4*p.ρ ∧
      p.capRadius ≤ dist z (-pole p.capRadius) ∧ p.r-p.ρ ≤ dist z (pole p.r) := by
  constructor
  · intro hz
    let A := {w : ℂ | |w.im| ≤ 4*p.ρ ∧
      p.capRadius ≤ dist w (-pole p.capRadius) ∧ p.r-p.ρ ≤ dist w (pole p.r)}
    have hc : IsClosed A := (isClosed_le Complex.continuous_im.abs continuous_const).inter
      ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
        (isClosed_le continuous_const (continuous_id.dist continuous_const)))
    have ho : IsOpen {w : ℂ | |w.re| < p.ρ/2} :=
      isOpen_lt Complex.continuous_re.abs continuous_const
    apply closure_minimal _ hc (ho.inter_closure
      ⟨show |z.re| < p.ρ/2 by linarith only [p.size,hx],hz⟩)
    rintro w ⟨hw,h⟩
    have hm (i) (hf : w ∈ p.flank i) : w ∈ A := by
      have hh := p.pocket_arcs (p.flank_pocket i hf hw).1
      exact ⟨hf.1.le,hh.2.le,((sub_lt_self _ p.size).trans hh.1).le⟩
    rcases h with (h|h)|h
    · exact hm false h
    · exact ⟨h.2.2.1.le,(p.core_arcs h).2.le,(p.core_arcs h).1.le⟩
    exact hm true h
  rintro ⟨hy,hu,hl⟩
  have h₁ := lower_dist z p.r (by linarith only [(abs_le.mp hy).1,p.room,p.size])
  have h₂ := upper_dist z p.capRadius (by linarith only [(abs_le.mp hy).2,p.cap_large,p.size])
  exact p.central_filled ⟨by linarith only [hx,p.size],
    abs_lt.mpr ⟨by linarith only [hl,h₁,hx,p.size],by linarith only [hu,h₂,hx,p.size]⟩⟩ hu hl

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
