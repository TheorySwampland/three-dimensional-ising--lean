module

public import UniqueCFT.Lattice.Curve.AxialComparison
public import UniqueCFT.Lattice.Planar.Mixed.Boundary
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A marked point at a straight edge of the classical record.
The two quantum sides have opposite inward cones relative to that
record. The free crossings need quadratic control only away from
the marked point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Metric Narrow Planar PlanePartition Geometry.Kelvin Filter
open scoped Topology

def BoundaryPoint (U W V : Set ℂ) (q : ℂ) : Prop :=
  ∃ (l κ : ℝ) (e : ℂ) (K b : ℝ), RelativeCone U W q l κ e ∧
    RelativeCone V W q l κ (-e) ∧ StraightBoundary W q e l ∧
    0 ≤ K ∧ b ∈ Ioc (0:ℝ) 1 ∧
    ∀ p ∈ closure U ∩ closure V, p ∈ ball q l → p ≠ q →
      p ∉ closure W ∧ ∃ n : ℂ, QuadraticAt U p n K ∧ b ≤ dot n (-e)

variable {U W V A A' : Set ℂ} {q e : ℂ} {l r κ : ℝ}

theorem relative_agrees (ha : RelativeCone A W q r κ e)
    (hl : l ∈ Ioc 0 r) (hi : A' ∩ ball q l = A ∩ ball q l) :
    RelativeCone A' W q (l/8) ((min κ 1)/4) e := by
  have hk := ha.width
  refine RelativeCone.of_open (by linarith only [hl.1]) (by positivity) ha.unit ?_
  rintro p ⟨hp,hp'⟩ a h w hw
  have hv : p ∈ ball q l := ball_subset_ball (by linarith only [hl.1]) hp'
  have hm : p ∈ A := (hi.subset (show p ∈ A' ∩ ball q l from ⟨hp,hv⟩)).1
  have hn : w ∈ closure (A ∪ W) := ha.slide p
    ⟨subset_closure hm,ball_subset_ball (by linarith only [hl.1,hl.2]) hv⟩ a
    ⟨h.1,by linarith only [h.2,hl.1,hl.2]⟩
    (ball_subset_ball (mul_le_mul_of_nonneg_right
      (by linarith only [hk,min_le_left κ (1:ℝ)] : min κ 1 / 4 ≤ κ) h.1.le) hw)
  have hx := InwardCone.step_region ha.unit hp' h hw
  refine _root_.mem_closure_iff.mpr ?_
  intro O ho hz
  obtain ⟨x,hx',he⟩ := _root_.mem_closure_iff.mp hn
    (O ∩ ball q l) (ho.inter isOpen_ball) ⟨hz,hx⟩
  exact ⟨x,hx'.1,he.imp_left fun hA => (hi.symm.subset ⟨hA,hx'.2⟩).1⟩

theorem BoundaryPoint.charts {allowed : ℝ → Prop} (h : BoundaryPoint U W V q)
    (hp : PlanePartition U W V) (hq : q ∈ closure U ∩ closure V)
    (ha : ∃ᶠ s in 𝓝[>] (0:ℝ), allowed s) :
    ∃ l κ e, RelativeCone U W q l κ e ∧ RelativeCone V W q l κ (-e) ∧
      StraightBoundary W q e l ∧
      ∀ ε : ℝ, 0 < ε → ∃ l' ∈ Ioc 0 (min ε l), ∃ ρ > 0,
        AxialComparison allowed U W V q e (l'/8) ((min κ 1)/4) ρ := by
  obtain ⟨l,κ,e,K,b,hu,hv,hw,hK,hb,hreg⟩ := h
  refine ⟨l,κ,e,hu,hv,hw,?_⟩
  intro ε hε
  let r := min ε l
  have hr : 0 < r := lt_min hε hu.radius
  have hr' : r ∈ Ioc 0 l := ⟨hr,min_le_right _ _⟩
  have hk := hu.width
  obtain ⟨δ,hδ,hscale⟩ := crossing_scale (show 0 < r/8 by positivity)
    (show 0 < min κ 1 / 4 by positivity) hb.1 hb.2 hK
  obtain ⟨g⟩ := hscale (δ/2) ⟨half_pos hδ,half_lt_self hδ⟩
  have hd : RelativeData U W V q e (r/8) (min κ 1 / 4) b K (δ/2) := by
    refine ⟨hp,relative_agrees hu hr' rfl,relative_agrees hv hr' rfl,hq.1,
      ⟨q,hq.2,mem_ball_self (half_pos hδ)⟩,?_⟩
    intro p hx hh hd
    apply hreg p hx (ball_subset_ball (by linarith only [hr'.1,hr'.2]) hh)
    intro he
    rw [he,dist_self] at hd
    exact (half_pos hδ).not_ge hd
  exact ⟨r,⟨hr,le_rfl⟩,δ/2,half_pos hδ,hd.comparison g ha⟩

end UniqueCFT.Entropy.Sweep.Curve
end
