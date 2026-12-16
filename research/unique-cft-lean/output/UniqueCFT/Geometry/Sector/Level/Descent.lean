module

public import UniqueCFT.Geometry.Sector.Level.Envelope
public import UniqueCFT.Geometry.Sector.Level.Staircase
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Uniform refinement on growing intervals suffices for pointwise
descent to any bounded upper semicontinuous profile. The valuation
identity passes through the four descending sequences simultaneously. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Level

open Filter Set
open scoped Topology

variable {H : (ℝ → ℝ) → ℝ} {a b c d z : ℝ} {F G : ℝ → ℝ} {A B : Set ℝ}

namespace Mesh

def level (F : ℝ → ℝ) (n : ℕ) := roof (2^n) F

theorem level_band (hf : Band c d F) (n : ℕ) : Band c d (level F n) :=
  roof_band (by positivity) hf.bounds

theorem decreasing (hf : Band c d F) : Antitone (level F) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [level, pow_succ',level]
  exact roof_refines (by positivity) hf.bounds

theorem level_limit (hf : Band c d F) (x : ℝ) :
    Tendsto (fun n => level F n x) atTop (𝓝 (F x)) := by
  have hm : Tendsto (fun n : ℕ => ((2^n:ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le (star_price hf.bounds
      (star_self (show (0:ℕ) < 2^n by positivity) x))
  intro b hb
  obtain ⟨r,hx,hr⟩ := exists_between hb
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hf.regular x r hx)
  filter_upwards [hm.eventually (eventually_gt_atTop (|x|+1)),
    (tendsto_inv_atTop_zero.comp hm).eventually_lt_const hδ] with n hn ht
  apply lt_of_le_of_lt _ hr
  apply roof_le (show (0:ℕ) < 2^n by positivity)
  rintro y ⟨i,hi,hy⟩
  have he : dist y x < δ := by
    rw [Real.dist_eq]
    exact (small_cell (by positivity) hn hi hy).trans_lt ht
  exact (show F y < r from hd (Metric.mem_ball.mpr he)).le

theorem step_identity (h : Laws H) (hc : 0 < c) (hf : Band c d F) (hg : Band c d G) (n : ℕ) :
    H (level F n) + H (level G n) =
      H (level F n ⊔ level G n) + H (level F n ⊓ level G n) := by
  have hm : (0:ℕ) < 2^n := by positivity
  exact (grid hm).valuation h hc (level_band hf n) (level_band hg n)
    (height_range hm hf.bounds) (height_range hm hg.bounds) (roof_fits hm F) (roof_fits hm G)

end Mesh

open Mesh

theorem Laws.valuation (h : Laws H) (hc : 0 < c) (hf : Band c d F) (hg : Band c d G) :
    H F + H G = H (F ⊔ G) + H (F ⊓ G) := by
  have ht := h.descend hc (level_band hf) hf (decreasing hf) (level_limit hf)
  have hu := h.descend hc (level_band hg) hg (decreasing hg) (level_limit hg)
  have hv := h.descend (F := fun n => level F n ⊔ level G n) hc
    (fun n => (level_band hf n).sup (level_band hg n)) (hf.sup hg)
    (fun _ _ hn => sup_le_sup (decreasing hf hn) (decreasing hg hn))
    (fun y => (level_limit hf y).max (level_limit hg y))
  have hw := h.descend (F := fun n => level F n ⊓ level G n) hc
    (fun n => (level_band hf n).inf (level_band hg n)) (hf.inf hg)
    (fun _ _ hn => inf_le_inf (decreasing hf hn) (decreasing hg hn))
    (fun y => (level_limit hf y).min (level_limit hg y))
  exact tendsto_nhds_unique ((ht.add hu).congr fun n => step_identity h hc hf hg n) (hv.add hw)

end UniqueCFT.Geometry.Sector.Level
end
