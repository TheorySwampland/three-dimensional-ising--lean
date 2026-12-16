module

public import UniqueCFT.Entropy.Pulse.Reversal.Plate
public import UniqueCFT.Entropy.Pulse.Exterior
public import UniqueCFT.Geometry.Pulse.DevelopAlgebra

/-! Recovering the upper seam from a repair theorem for vertical
panels on a null plane. The target contains the tube exterior and only
the part of the arms common to the two different endpoint frames. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord Set

variable {R h τ k : ℝ}

variable {a u : ℝ} {side : Bool} {w v : Path}

open PulseWord.Algebra
open Sweep (CircleCover)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H}

variable {p : Point} {T : VonNeumannAlgebra H}

def PanelRepair (N : Net H) : Prop :=
  ∀ {a L b c : ℝ} {r : Rails a L} {U : Set Point} {T : VonNeumannAlgebra H},
    r.Guarded → (∀ y, y ∉ Icc b c → r.g y = 0) → IsOpen U →
    (∀ x ∈ Icc b c, ∀ y, y ≤ r.g x → (0,x,y) ∈ U) →
    N.alg (r.upper ∩ U) ≤ T → N.alg (region r.g ∩ U) ≤ T →
    ∀ x ∈ Icc b c, (0,x,r.g x) ∈ N.localRegion T

def commonArm (N : Net H) (R h τ k : ℝ) (w : Path) :=
  join (join (N.alg (disk R)) (N.alg (outward R h τ k true w))).commutant
    (N.alg (crossing R h τ k w))

theorem crossing_open (R h τ k : ℝ) (w : Path) : IsOpen (crossing R h τ k w) :=
  (outward_open _ _ _ _ _ _).inter
    ((pathFrame _ _ _ _ _).isOpenMap _ (outward_open _ _ _ _ _ _))

theorem RailMotion.local_return (V : RailMotion N Ω R)
    (h : railFrame R p ∈ N.localRegion (conjugate V.op T)) : p ∈ N.localRegion T := by
  obtain ⟨U,ho,hp,he⟩ := h
  have hm := ho.preimage (continuous_railFrame R)
  refine ⟨_,hm,hp,?_⟩
  have hv : conjugate V.op (N.alg (railFrame R ⁻¹' U)) ≤ conjugate V.op T := by
    rw [V.image _ hm]
    exact (N.mono (image_preimage_subset _ _)).trans he
  simpa only [conjugate_inv] using conjugate_le.mp hv

theorem RailMotion.image_common (V : RailMotion N Ω R) (h τ k : ℝ) (w : Path) :
    conjugate V.op (commonArm N R h τ k w) =
      join (wholeTube N R h τ k w).commutant
        (N.alg (railFrame R '' crossing R h τ k w)) := by
  rw [commonArm,conjugate_join,← conjugate_commutant,V.whole_eq,
    V.image _ (crossing_open _ _ _ _ _)]
  rfl

theorem Speed.upper_seam (s : Speed R h τ k) (hl : Local N.alg) (hr : PanelRepair N)
    (V : RailMotion N Ω R) (hw : Path.Straight w) (ha : a ∈ Ioo 0 (duration h w)) :
    sweepPoint R h τ k true w a R ∈ N.localRegion (commonArm N R h τ k w) := by
  apply V.local_return
  rw [V.image_common,sweepPoint,s.edge_upper]
  have hx : s.top w a ∈ Ioo 0 (duration h w) := by
    have h₁ := (s.top w).strictMono ha.1
    have h₂ := (s.top w).strictMono ha.2
    have hb := (s.ends hw (a := 0) (fun h => (lt_irrefl _) h.1)).1
    have hc := (s.ends hw (a := duration h w) (fun h => (lt_irrefl _) h.2)).1
    rw [s.top_apply,hb,mul_zero,add_zero] at h₁
    rw [s.top_apply w (duration h w),hc,mul_zero,add_zero] at h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨b,c,hb,hc,hi,hf⟩ := s.compact_repair hw hx
  refine hr (s.guarded hw) hf (s.open_plate w) ?_ ?_ ?_ _ hi
  · exact fun _ hy _ hu => s.plate_covers hw ⟨hb.trans_le hy.1,hy.2.trans_lt hc⟩ hu
  · exact (N.mono inter_subset_left).trans
      ((le_join_left _ _).trans ((s.outer_le hl hw).trans (le_join_left _ _)))
  exact (N.mono (s.plate_inward hw)).trans (le_join_right _ _)

end UniqueCFT.Entropy.Pulse
end
