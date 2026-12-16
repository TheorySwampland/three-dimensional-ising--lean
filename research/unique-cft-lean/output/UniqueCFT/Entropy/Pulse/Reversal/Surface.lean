module

public import UniqueCFT.Entropy.Pulse.Reversal.Arc
public import UniqueCFT.Geometry.Pulse.ArmCausal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a spacelike graph containing all moving semicircles, the
intersection with an open arm consists exactly of the interior
parameters of the sweep. This identifies both edges and both tips. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord Set

variable {R h τ k : ℝ}

variable {a u : ℝ} {side : Bool} {w v : Path}

def SweepGraph (R h τ k : ℝ) (side : Bool) (w : Path) (f : Slice) : Prop :=
  ∀ a ∈ Icc 0 (duration h w), ∀ u ∈ Icc (-R) R, sweepPoint R h τ k side w a u ∈ f.graph

variable {f : Slice} {p : Point}

theorem Speed.sweep_coordinate (s : Speed R h τ k) (side : Bool) (w : Path)
    (a : ℝ) (hu : |u| ≤ R) :
    orient side (sweepPoint R h τ k side w a u).2.1 =
      width R u + s.position w hu a := by
  simp only [sweepPoint, Geometry.Pulse.cap, orient_twice, position_apply]
  ring

theorem Speed.sweep_unique (s : Speed R h τ k) (side : Bool) (w : Path)
    {d t : ℝ} (hu : |u| ≤ R)
    (he : sweepPoint R h τ k side w a u = sweepPoint R h τ k side w d t) :
    a = d ∧ u = t := by
  have hu' : u = t := congrArg (fun p : Point => p.2.2) he
  subst t
  have h := congrArg (fun p : Point => orient side p.2.1) he
  simp only [s.sweep_coordinate side w _ hu] at h
  exact ⟨(s.position w hu).injective (add_left_cancel h), rfl⟩

theorem Speed.sweep_mem (s : Speed R h τ k) (hf : SweepGraph R h τ k side w f)
    (ha : a ∈ Ioo 0 (duration h w)) (hu : u ∈ Ioo (-R) R) :
    sweepPoint R h τ k side w a u ∈ outward R h τ k side w := by
  have hg := hf a (Ioo_subset_Icc_self ha) u (Ioo_subset_Icc_self hu)
  have hv := (abs_lt.mpr hu).le
  have hl := (s.position w hv).strictMono ha.1
  have hr := (s.position w hv).strictMono ha.2
  rw [s.position_before _ _ (mul_pos s.shoulder s.step).le] at hl
  rw [outward,arm_eq_rawArm _ _ _ (continuous_pathBend _ _ _ _)
    (continuous_pathDrift _ _ _ _)]
  refine ⟨⟨abs_lt.mpr hu, ?_, ?_⟩, ?_, ?_⟩
  · rw [s.sweep_coordinate _ _ _ hv]
    exact lt_add_of_pos_right _ hl
  · intro t ht
    rw [← s.sweep_start side w]
    apply f.separate hg (hf 0 ⟨le_rfl,duration_nonneg s.step.le w⟩ t ht)
    intro he
    exact ha.1.ne' (s.sweep_unique _ _ hv he).1
  · rw [s.sweep_coordinate _ _ _ hv]
    change width R u + s.position w hv a < width R u + duration h w + pathBend h τ k w _ * u
    simp only [position_apply] at hr ⊢
    linarith only [hr]
  intro z hz
  have ht : z.1 ∈ Icc (-R) R := by
    rcases hz with hz | hz
    · exact hz.1
    rcases hz.1 with h | h
    · exact (show z.1 = -R from h).symm ▸ left_mem_Icc.mpr (neg_le_self s.radius.le)
    exact (show z.1 = R from h).symm ▸ right_mem_Icc.mpr (neg_le_self s.radius.le)
  have hx := boundary_fraction hz
  have hn := duration_nonneg s.step.le w
  apply f.separate hg (hf (z.2 * duration h w)
    ⟨mul_nonneg hx.1 hn,mul_le_of_le_one_left hn hx.2⟩ _ ht)
  intro he
  obtain ⟨ha',hu'⟩ := s.sweep_unique side w hv he
  rcases hz with hz | hz
  · rw [show z.2 = 1 from hz.2, one_mul] at ha'
    exact ha.2.ne ha'
  rcases hz.1 with h | h
  · exact hu.1.ne' (hu'.trans h)
  exact hu.2.ne (hu'.trans h)

theorem Speed.exists_sweep (s : Speed R h τ k) (hf : SweepGraph R h τ k side w f)
    (hp : p ∈ f.graph) (hx : p ∈ outward R h τ k side w) :
    ∃ a ∈ Ioo 0 (duration h w), ∃ u ∈ Ioo (-R) R, sweepPoint R h τ k side w a u = p := by
  have hm : p ∈ rawArm R (duration h w) side (pathBend h τ k w) (pathDrift h τ k w) :=
    interior_subset hx
  have hu := hm.1.1
  obtain ⟨a,ha⟩ := (s.position w hu.le).surjective (orient side p.2.1 - width R p.2.2)
  have ha' : a ∈ Ioo 0 (duration h w) := by
    constructor
    · apply (s.position w hu.le).lt_iff_lt.mp
      rw [ha,s.position_before _ _ (mul_pos s.shoulder s.step).le]
      exact sub_pos.mpr hm.1.2.1
    apply (s.position w hu.le).lt_iff_lt.mp
    rw [ha,position_apply]
    linarith only [hm.2.1]
  refine ⟨a, ha', p.2.2, abs_lt.mp hu, ?_⟩
  have he : (sweepPoint R h τ k side w a p.2.2).2.1 = p.2.1 := by
    have h := s.sweep_coordinate side w a hu.le
    rw [ha,add_sub_cancel] at h
    exact (show Function.Injective (orient side) from
      Function.LeftInverse.injective (orient_twice side)) h
  by_contra hn
  have hs := f.separate (hf a (Ioo_subset_Icc_self ha') _ (abs_le.mp hu.le)) hp hn
  rw [spacelike,he,sub_self,show (sweepPoint R h τ k side w a p.2.2).2.2 = p.2.2 from rfl,
    sub_self,mul_zero] at hs
  norm_num at hs

end UniqueCFT.Entropy.Pulse
end
