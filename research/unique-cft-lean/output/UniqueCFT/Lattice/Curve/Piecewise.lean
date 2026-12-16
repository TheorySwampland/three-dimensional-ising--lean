module

public import UniqueCFT.Lattice.Curve.CrossingData
public import UniqueCFT.Lattice.Planar.Mixed.AxialCover
public import UniqueCFT.Lattice.Planar.Mixed.Quadratic
public import UniqueCFT.Lattice.Planar.Mixed.Clip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Static geometry of a compact mixed interface. At ordinary points
the rolling balls supply uniform quadratic control of all small
perturbations. A finite set of vertices is handled before any adjacent
part is displaced, so there only the punctured estimate is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Metric Geometry.Kelvin Planar PlanePartition Narrow Filter
open scoped Topology

def RegularPoint (U V : Set ℂ) (q : ℂ) : Prop :=
  ∃ (l κ : ℝ) (e : ℂ) (a b : ℝ), InwardCone U q l κ e ∧ InwardCone V q l κ (-e) ∧
    0 < a ∧ b ∈ Ioc (0:ℝ) 1 ∧ (∀ z ∈ ball q l, z ∉ closure U → z ∈ V) ∧
    ∀ p ∈ closure U ∩ closure V, p ∈ ball q l →
      ∃ n : ℂ, BallAt U p n a ∧ b ≤ dot n (-e)

def SpecialPoint (U W V : Set ℂ) (q : ℂ) : Prop :=
  ∃ (l κ : ℝ) (e : ℂ) (K b : ℝ), InwardCone U q l κ e ∧ InwardCone V q l κ (-e) ∧
    0 ≤ K ∧ b ∈ Ioc (0:ℝ) 1 ∧
    ∀ p ∈ closure U ∩ closure V, p ∈ ball q l → p ≠ q →
      p ∉ closure W ∧ ∃ n : ℂ, QuadraticAt U p n K ∧ b ≤ dot n (-e)

structure RegularInterface (U W V : Set ℂ) (F : Finset ℂ) : Prop where
  marks : (F : Set ℂ) ⊆ closure U ∩ closure V
  special : ∀ q ∈ F, SpecialPoint U W V q
  regular : ∀ q ∈ closure U ∩ closure V, q ∉ F → RegularPoint U V q

variable {U W V : Set ℂ} {q e : ℂ} {l r a b κ ρ : ℝ} {F : Finset ℂ}

theorem RegularInterface.conical (h : RegularInterface U W V F) : Conical U V := by
  intro q hq
  by_cases he : q ∈ F
  · obtain ⟨l,κ,e,_,_,hu,_⟩ := h.special q he
    exact ⟨l,κ,e,hu⟩
  obtain ⟨l,κ,e,_,_,hu,_⟩ := h.regular q hq he
  exact ⟨l,κ,e,hu⟩

theorem regular_clear (hp : PlanePartition U W V)
    (hi : ∀ z ∈ ball q l, z ∉ closure U → z ∈ V) : Disjoint (ball q l) W :=
  disjoint_left.mpr fun z hz hw => disjoint_left.mp hp.center_right hw
    (hi z hz (disjoint_left.mp (away_closure hp.center hp.left_center.symm) hw))

theorem near_rest (h : PlanePartition U W V) (hn : U.Nonempty) (hq : q ∈ closure V)
    (hρ : 0 < ρ) (c : Cutoff) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (closure (rest U V (c.width t)) ∩ ball q ρ).Nonempty := by
  obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp hq ρ hρ
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (h.infDist_pos hn hz))] with t ht hh
  have hl : c.width t z ≤ t := mul_le_of_le_one_right (show 0 < t from ht).le (c.range z).2
  exact ⟨z,subset_closure ⟨hz,hl.trans_lt hh⟩,mem_ball'.mpr hd⟩

theorem regular_crossing (hp : PlanePartition U W V) (hn : U.Nonempty)
    (hb : Bornology.IsBounded U ∨ Bornology.IsBounded V) (hc : Conical U V)
    (hq : q ∈ closure U ∩ closure V) (hu : InwardCone U q l κ e)
    (hv : InwardCone V q l κ (-e)) (ha : 0 < a) (hb' : b ∈ Ioc 0 1)
    (hi : ∀ z ∈ ball q l, z ∉ closure U → z ∈ V)
    (hr : ∀ p ∈ closure U ∩ closure V, p ∈ ball q l →
      ∃ n, BallAt U p n a ∧ b ≤ dot n (-e)) (hρ : 0 < ρ) (c : Cutoff) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      CrossingData (grow U V (c.width t)) W (rest U V (c.width t)) q e
        (l/8) ((min κ 1)/4) (b/2) (16*(1+1/a)) ρ := by
  have hw := regular_clear hp hi
  have he : ‖-e‖ = 1 := by rw [norm_neg,hu.unit]
  filter_upwards [c.partition hp hn hb hc,c.cones hp hn hu hv hw,near_rest hp hn hq.2 hρ c,
    c.quadratic hp hn hi he hb' ha hu.radius hr] with t ht hm hk hg
  refine ⟨ht,hm.1,hm.2,closure_mono subset_union_left hq.1,hk,?_⟩
  intro p hP hl _
  exact ⟨disjoint_left.mp (away_closure isOpen_ball hw)
    (ball_subset_ball (by linarith only [hu.radius]) hl),
    hg p hP (ball_subset_ball (by linarith only [hu.radius]) hl)⟩

theorem special_crossing (h : PlanePartition U W V) (hq : q ∈ closure U ∩ closure V)
    (hu : InwardCone U q l κ e) (hv : InwardCone V q l κ (-e))
    {K : ℝ} (hi : ∀ p ∈ closure U ∩ closure V, p ∈ ball q l → p ≠ q →
      p ∉ closure W ∧ ∃ n, QuadraticAt U p n K ∧ b ≤ dot n (-e))
    (hl : r ∈ Ioc 0 l) (hρ : 0 < ρ) :
    CrossingData U W V q e (r/8) ((min κ 1)/4) b K ρ := by
  refine ⟨h,Cutoff.cone_agrees hu hl rfl,Cutoff.cone_agrees hv hl rfl,hq.1,
    ⟨q,hq.2,mem_ball_self hρ⟩,?_⟩
  intro p hp hd hx
  apply hi p hp (ball_subset_ball (by linarith only [hl.1,hl.2]) hd)
  intro he
  rw [he,dist_self] at hx
  exact hρ.not_ge hx

end UniqueCFT.Entropy.Sweep.Curve
end
