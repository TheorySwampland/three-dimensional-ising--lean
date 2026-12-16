module

public import UniqueCFT.Entropy.Repair.Join.Shift
public import UniqueCFT.Geometry.Repair.ShiftBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-! Transfer the exclusion of the neighboring tangent disk to a root
partway along a signed section. If the old horizontal coordinate is
negative, the original section still reaches that point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join

open Geometry Set Real Metric Sweep.Anchor

variable {G : CapGraph} {N s θ δ x u t L : ℝ} {p : Plane} {z : ℂ}

theorem upper_edge (u : ℝ) (z : ℂ) :
    RepairArc.edge (-u) z = dist (-z) (pole u)^2-u^2 := by
  have he : (⟨0,- -u⟩ : ℂ) = -pole u := by apply Complex.ext <;> simp [pole]
  rw [RepairArc.edge_dist,he,← dist_neg_neg z,neg_neg,neg_sq]

theorem offset_avoid (hb : Branch G N p θ s δ L)
    (hl : L ∈ Ioc 0 (1/2)) (ht : 0 < t) (ht' : t ≤ G.T)
    (hs : N*|s| ∈ Icc (t/3) (2*t/3)) (hu : 0 < u)
    (hA : ∀ v : ℂ, 0 ≤ v.re → dist (-v) (pole u) < u → v ∉ localSide G.body N p θ s δ)
    (hx : x ∈ Icc 0 (L/2)) (hz : ‖z‖ ≤ t/16) (hq : 0 ≤ z.re)
    (hd : dist (-z) (pole u) < u) :
    z ∉ localSide G.body N (RepairField.position p θ s δ x)
      (θ+δ*sign s*x) s δ := by
  have hr := mul_pos hb.scale (abs_pos.mpr hb.signed)
  have hy : 0 < z.im := neg_neg_iff_pos.mp (show -z.im < 0 from (pole_below hd).2.2)
  rw [localSide,mem_preimage,shift hb.scale hb.signed hb.direction]
  let v := RepairArc.chart (N*|s|) x z
  change v ∉ localSide G.body N p θ s δ
  have hx' : x ≤ 1/4 := by linarith only [hx.2,hl.2]
  rcases le_total 0 v.re with hv|hv
  · refine hA v hv ?_
    have hh : RepairArc.edge (-u) z < 0 := by
      rw [upper_edge,sub_neg]
      exact (sq_lt_sq₀ dist_nonneg hu.le).mpr hd
    have hsin := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith only [hx',two_le_pi])
    have hcos := cos_pos_of_mem_Ioo (show x ∈ Ioo (-(π/2)) (π/2) from
      ⟨by linarith only [hx.1,two_le_pi],by linarith only [hx',two_le_pi]⟩)
    have h₀ : RepairArc.edge (-u) v < 0 :=
      RepairArc.shift_disk hsin hcos (by linarith only [hy,hr]) hv
        (by linarith only [hu,hr]) hh
    rwa [upper_edge,sub_neg,sq_lt_sq₀ dist_nonneg hu.le] at h₀
  have hn : ‖v‖ < t/4 := by
    refine (RepairArc.shift_norm hr hx.1 z).trans_lt ?_
    linarith only [hz,mul_le_mul hs.2 hx' hx.1 (by linarith only [ht]),ht]
  have hp : N*|s| < dist v (pole (N*|s|)) := by
    rw [← sq_lt_sq₀ hr.le dist_nonneg,← sub_pos,pole,← RepairArc.edge_dist (N*|s|) v]
    change 0 < RepairArc.edge (N*|s|) (RepairArc.chart (N*|s|) x z)
    rw [RepairArc.shift_radius,RepairArc.edge]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (mul_pos two_pos hr) hy)
  have h₁ : -v.re ≤ N*|s| * sin L := RepairArc.shift_span hr hl hx hq
    (by linarith only [(Complex.im_le_norm z).trans hz,hs.1,ht])
  have h₂ : -(N*|s|) < v.im := by
    linarith only [(abs_lt.mp ((Complex.abs_im_le_norm v).trans_lt hn)).1,hs.1,ht]
  exact fun he => hp.not_ge ((hb.mem_wide hl hv h₁ h₂
    (by linarith only [hn,ht']) (.inr hp.ne')).mp he).le

end UniqueCFT.Entropy.Repair.Join
end
