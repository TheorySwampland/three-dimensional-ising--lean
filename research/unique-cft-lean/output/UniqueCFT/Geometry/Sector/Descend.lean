module

public import UniqueCFT.Geometry.Sector.Prior
public import UniqueCFT.Geometry.Sector.Level.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! A decreasing sequence of upper semicontinuous bounded profiles
exhausts the limiting open cone. The extremizing direction may vary
with the index. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut Filter Set
open scoped Topology

variable {c a b : ℝ} {p q : Point} {F : Profile}

open Pulse

private theorem price_far (hp : p ∈ cone F) (d : ℝ) :
    ∃ R : ℝ, ∀ y : ℝ, R ≤ |y| → d ≤ price p y := by
  let u := p.2.1 / depth 0 p
  refine ⟨|u| + Real.sqrt (d * height 0 p),fun y hy => ?_⟩
  have hn : Real.sqrt (d * height 0 p) ≤ |y-u| := by
    linarith only [hy, abs_sub_abs_le_abs_sub y u]
  have hb := (Real.sqrt_le_iff.mp hn).2
  rw [sq_abs] at hb
  exact ((le_div_iff₀ (cone_height hp)).mpr hb).trans
    (le_add_of_nonneg_left (inv_pos.mpr (cone_depth hp)).le)

private theorem sublevel_open (p : Point) {g : Profile} (h : UpperSemicontinuous g) :
    IsOpen {x | g x < price p x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨u,ha,hb⟩ := exists_between (show g x < price p x from hx)
  have hm : Continuous (price p) := by unfold price; fun_prop
  filter_upwards [h x u ha,(hm.tendsto x).eventually (lt_mem_nhds hb)] with y h₁ h₂
  exact h₁.trans h₂

theorem exists_descend {d : ℝ} {V : ℕ → Profile} (hv : ∀ n, Level.Band c d (V n))
    (ha : Antitone V) (hl : ∀ y, Tendsto (fun n => V n y) atTop (𝓝 (F y)))
    (hp : p ∈ cone F) : ∃ n, p ∈ cone (V n) := by
  obtain ⟨q,hq,he,ht⟩ := exists_future_of_mem hp
  obtain ⟨R,hR⟩ := price_far hq d
  let U (n : ℕ) := {x | V n x < price q x}
  have hu : Directed (· ⊆ ·) U := by
    intro n m
    refine ⟨max n m,fun x hx => (ha (le_max_left _ _) x).trans_lt hx,
      fun x hx => (ha (le_max_right _ _) x).trans_lt hx⟩
  have hu' : Icc (-R) R ⊆ ⋃ n, U n := by
    intro y _
    obtain ⟨n,hn⟩ := ((hl y).eventually (gt_mem_nhds (cone_price_lt hq y))).exists
    exact mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨n,hn⟩ := isCompact_Icc.elim_directed_cover U
    (fun i => sublevel_open q (hv i).regular) hu' hu
  refine ⟨n,cone_of_prior (cone_future hq) (cone_future hp)
    (by rw [he,dist_self]; exact sub_pos.mpr ht) ?_⟩
  intro y
  rcases le_total |y| R with h|h
  · exact le_of_lt (hn (abs_le.mp h))
  · exact ((hv n).bounds y).2.trans (hR y h)

theorem descend_union {d : ℝ} {V : ℕ → Profile} (hv : ∀ n, Level.Band c d (V n))
    (ha : Antitone V) (hl : ∀ y, Tendsto (fun n => V n y) atTop (𝓝 (F y))) :
    cone F = ⋃ n, cone (V n) := by
  refine Subset.antisymm (fun _ hp => mem_iUnion.mpr (exists_descend hv ha hl hp))
    (iUnion_subset fun n => cone_anti ?_)
  exact fun y => le_of_tendsto (hl y) ((eventually_ge_atTop n).mono fun _ hi => ha hi y)

end UniqueCFT.Geometry.Sector
end
