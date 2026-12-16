module

public import UniqueCFT.Geometry.Pulse.RailDiskTail
public import UniqueCFT.Geometry.Pulse.RailGuard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The open part of the two-rail channel spacelike to the fixed
horizontal tails. It is nonempty even for intermediate profiles whose
gap is smaller than the diameter of the original disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Rails

open Wedge Set

variable {a L : ℝ} {s t : Rails a L} {p q : Point}

def capped (s : Rails a L) : Set Point :=
  s.channel ∩ interior {p | ∀ q ∈ tails a L, spacelike p q}

theorem open_capped (s : Rails a L) : IsOpen s.capped := s.open_channel.inter isOpen_interior

theorem capped_anti (h : s ≤ t) : t.capped ⊆ s.capped :=
  fun _ hp => ⟨channel_anti h hp.1, hp.2⟩

theorem capped_tails (hp : p ∈ s.capped) (hq : q ∈ tails a L) : spacelike p q :=
  (show ∀ q ∈ tails a L, spacelike p q from interior_subset hp.2) q hq

theorem subset_capped (s : Rails a L) {U : Set Point} (ho : IsOpen U)
    (hu : U ⊆ s.channel) (ht : ∀ p ∈ U, ∀ q ∈ tails a L, spacelike p q) : U ⊆ s.capped :=
  subset_inter hu (interior_maximal (fun p hp => ht p hp) ho)

private theorem Guarded.upper_cover (h : s.Guarded) :
    ∃ d : ℝ, 0 < d ∧ s.g ≤ cover (d,0,0) := by
  obtain ⟨ε,hε,hz⟩ := h.near
  obtain ⟨M,hM⟩ := s.bounded_g
  let d := ε^2 / (|M| + 1)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,fun x => ?_⟩
  simp only [cover,zero_add,zero_sub,neg_sq]
  rcases le_total x ε with he | he
  · rw [(hz _ (Or.inl he)).1]
    exact div_nonneg (sq_nonneg _) hd.le
  · apply (le_abs_self _).trans ((hM x).trans ((le_abs_self _).trans ?_))
    rw [le_div_iff₀ hd]
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans ?_
    rw [show (|M|+1)*d = ε^2 by
      unfold d; rw [mul_comm, div_mul_cancel₀ _ (by positivity)]]
    exact pow_le_pow_left₀ hε.le he _

private theorem lower_cover (s : Rails a L) : ∃ d : ℝ, 0 < d ∧ -s.k ≤ cover (a,0,-d) := by
  obtain ⟨d,hd,hg⟩ := s.gap
  refine ⟨d,hd,fun y => ?_⟩
  have he := hg 0 y
  rw [s.g_out 0 (by simp)] at he
  simp only [cover,Pi.neg_apply]
  linarith only [he]

theorem Guarded.capped_nonempty (h : s.Guarded) : s.capped.Nonempty := by
  obtain ⟨r,hr,hu⟩ := h.upper_cover
  obtain ⟨d,hd,hl⟩ := lower_cover s
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min s.pos (lt_min hr hd))
  have hxa := hx'.trans_le (min_le_left _ _)
  have hxr := hx'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hxd := hx'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨(x,0,x), ⟨?_,?_⟩, ?_⟩
  · apply region_anti hu
    apply future_subset
    exact ⟨hx,hxr,by simpa using mul_pos hx (sub_pos.mpr hxr)⟩
  · change reflect (shiftRail a (x,0,x)) ∈ region (-s.k)
    apply region_anti hl
    apply future_subset
    change 0 < -(x-a) ∧ -(x-a) < a ∧ (0-0 : ℝ)^2 < (-x - -d)*(a - -(x-a))
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), neg_sub_neg]
    exact ⟨by linarith only [hxa],by linarith only [hx],
      mul_pos (sub_pos.mpr hxd) (by linarith only [hx])⟩
  · let R := a/2
    have he : 2*R = a := by unfold R; ring
    have hsub : railFrame R '' disk R ⊆ {p | ∀ y ∈ tails a L, spacelike p y} := by
      rintro _ ⟨p,hp,rfl⟩ q hq
      exact spacelike_disk_tails s.length hp (he.symm ▸ hq)
    apply interior_maximal hsub (isOpen_railFrame R (isOpen_disk _))
    refine ⟨plane ⟨0,R-x⟩,plane_mem_disk.mpr ?_,?_⟩
    · have hv : |R-x| < R := abs_lt.mpr ⟨by linarith only [hxa, he], by linarith only [hx]⟩
      refine ⟨hv,?_⟩
      have hm : 0 < R^2 - (R-x)^2 :=
        sub_pos.mpr (sq_lt_sq' (abs_lt.mp hv).1 (abs_lt.mp hv).2)
      exact (abs_zero).trans_lt (Real.sqrt_pos.mpr hm)
    · simp [railFrame,plane]

end UniqueCFT.Geometry.Pulse.Rails
end
