module

public import UniqueCFT.Lattice.Loop.Splice.Envelop
public import UniqueCFT.Lattice.Loop.Splice.Room
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the two finite disk covers and a common interval of pad
radii. All fitted windows contain the original two probes, have the
same transverse geometry, and grow strictly in the moving frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Narrow Anchor Curve Geometry.Collar.Chart
open Filter
open Geometry.Collar.Band (levels)
open scoped Topology

namespace Guard

variable {g : Bend} {r b L ρ δ : ℝ} (h : Guard g r b)

private def makeWall (hl : 4*r ≤ L) (H : Aperture g r b (2*L) ρ δ)
    {F : Bool → ℝ → Set ℂ}
    (hf : ∀ i, Thickens (Splice.remote g r b L i) (room g r b L i) r (F i))
    (ho : ∀ i, F i ρ ⊆ room g r b L i) : Wall g r b L ρ δ where
  base := H
  U := extend g r false (F false) ρ
  V := extend g r true (F true) ρ
  windows := by
    have hd (i) {z : ℂ} (hz : z ∈ extend g r i (F i) ρ) := H.toGuard.extend_data hl (ho i) hz
    have hw (i) : Bornology.IsBounded (extend g r i (F i) ρ) :=
      isBounded_iff_forall_norm_le.mpr ⟨2*L,fun _ hz => (hd i hz).2.1⟩
    have hb (i) : Disjoint (ball (0:ℂ) r) (extend g r i (F i) ρ) :=
      disjoint_left.mpr fun _ hz hu => (extend_out hu).not_ge (mem_ball_zero_iff.mp hz).le
    exact ⟨isOpen_ball,extend_open (hf false) g false ρ,extend_open (hf true) g true ρ,
      isBounded_ball,hw false,hw true,hb false,hb true,
      disjoint_left.mpr fun _ hz hu =>
        (show 0 < line r _ from (hd false hz).1).not_ge (neg_pos.mp (hd true hu).1).le⟩
  left_curve := H.toGuard.extend_curve (hf false) false ρ
  right_curve := H.toGuard.extend_curve (hf true) true ρ
  inlet := fun _ hz => (H.toGuard.extend_data hl (ho false) hz).1
  outlet := fun _ hz => neg_pos.mp (H.toGuard.extend_data hl (ho true) hz).1
  bound := fun _ hz => hz.elim (fun hu => (H.toGuard.extend_data hl (ho false) hu).2.1)
    (fun hu => (H.toGuard.extend_data hl (ho true) hu).2.1)
  locality := by
    intro z hz ht
    have hx : |line r z| ≤ g.d/128 := by linarith only [ht,H.small_pad,H.radius]
    exact hz.elim (fun hu => (H.toGuard.extend_data hl (ho false) hu).2.2.1 hx)
      (fun hu => (H.toGuard.extend_data hl (ho true) hu).2.2.1 hx)

include h

theorem series (hl : 4*r ≤ L) : ∃ c, Nonempty (Series g r b L c) := by
  have he (i) := exists_thickens h.reserve.pos (remote_compact g r b L i)
    (room_open g r b L i) (h.remote_room hl i)
  choose F hf using he
  let δ := fun ρ : ℝ => min (ρ/32) (ρ^2/(8*g.T))
  have ha : ∀ᶠ ρ in 𝓝[>] (0:ℝ), Aperture g r b (2*L) ρ (δ ρ) := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos g.radius (by norm_num : (0:ℝ)<1024))] with ρ hρ
    have ht : 0 < 8*g.T := mul_pos (by norm_num) g.total
    have hs := hρ.1
    have hδ : 0 < δ ρ := lt_min (by positivity) (div_pos (by positivity) ht)
    refine ⟨h,by linarith only [hl,h.reserve.pos],hδ,?_,?_,?_⟩
    · linarith only [show δ ρ ≤ ρ/32 from min_le_left _ _]
    · linarith only [hρ.2]
    rw [mul_comm,←le_div_iff₀ ht]
    exact min_le_right _ _
  have hh : ∀ᶠ ρ in 𝓝[>] (0:ℝ), Aperture g r b (2*L) ρ (δ ρ) ∧
      ∀ i, Splice.remote g r b L i ⊆ F i ρ ∧ F i ρ ⊆ room g r b L i :=
    ha.and (eventually_all.mpr fun i => (hf i).fits)
  obtain ⟨d,hd,hg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  let c := min d r/8
  have hc : 0 < c := div_pos (lt_min hd h.reserve.pos) (by norm_num)
  have hc' : 4*c < r := by
    unfold c
    linarith only [min_le_right d r,h.reserve.pos]
  have hr (ρ) (hρ : ρ ∈ levels c) : ρ ∈ Ioo 0 d := by
    have he : 8*c ≤ d := by unfold c; linarith only [min_le_left d r]
    exact ⟨hc.trans_le hρ.1,by linarith only [hc,hρ.2,he]⟩
  let wall := fun ρ hρ => makeWall hl (hg (hr ρ hρ)).1 hf
    (fun i => ((hg (hr ρ hρ)).2 i).2)
  refine ⟨c,⟨⟨hc,hc',δ,wall,?_,?_,?_,?_,?_⟩⟩⟩
  · intro ρ hρ σ _ hlt i z hz
    cases i
    · exact h.extend_grow (hf false) (hr _ hρ).1 hlt hz
    exact h.extend_grow (hf true) (hr _ hρ).1 hlt hz
  · exact fun ρ hρ => h.extend_cover ((hg (hr ρ hρ)).2 false).1
  · exact fun ρ hρ => h.extend_cover ((hg (hr ρ hρ)).2 true).1
  · exact fun ρ hρ _ hz => (h.extend_data hl ((hg (hr ρ hρ)).2 false).2 hz).2.2.2
  exact fun ρ hρ _ hz => (h.extend_data hl ((hg (hr ρ hρ)).2 true).2 hz).2.2.2

end Guard
end UniqueCFT.Entropy.Sweep.Splice
end
