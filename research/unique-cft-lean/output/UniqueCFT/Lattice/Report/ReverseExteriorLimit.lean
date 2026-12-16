module

public import UniqueCFT.Lattice.Report.ReverseBound
public import UniqueCFT.Lattice.Report.ReverseExterior
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! Full reverse means as limits of the finite fixed-exterior formula
used for differentiating the block specification. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Allowed

open QFTModel.Ising3D Filter Radial Response.Block
open Instrument (region)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n j l : ℕ} {W : Allowed P s} {V : Allowed P (s*n)}
    {hn : 0 < n} {t : ℝ} {w : Weight} {C : ℝ} {f : (Site → P.menu.A) → ℝ}

def exteriorBack (W : Allowed P s) (hn : 0 < n) (t : ℝ) (i : P.menu.I) (a : P.menu.A)
    (j : ℕ) (x y : Site → P.menu.A) (anchor : ↥(box (n*(j+2))) → P.menu.A)
    (f : (Site → P.menu.A) → ℝ) : ℝ :=
  let J := box (n*(j+2))
  let T := (P.menu.rule i).update hn t P.menu.mark
  ((region W.conditional J y anchor).observed (T.compile J a).law (box j) x).mean
    (fun z => f (Update.fill J a z))

namespace Follows

theorem exterior_gap (h : W.Follows V hn t) (a : P.menu.A)
    (hf : BoxUnit w f) (hl : l+1 ≤ j)
    (x y : Site → P.menu.A) (anchor : ↥(box (n*(j+2))) → P.menu.A) :
    |W.exteriorBack hn t V.slot a j x y anchor f - W.back hn t V.slot a (box j) x f| ≤
      2 * w.value⁻¹ ^ l + Reach.budget (l+1+1) (box j) (box j) := by
  let g := f ∘ cut a l
  have h₁ : |W.exteriorBack hn t V.slot a j x y anchor f -
      W.exteriorBack hn t V.slot a j x y anchor g| ≤ w.value⁻¹ ^ l := by
    unfold exteriorBack
    dsimp only
    rw [← Law.mean_sub]
    exact Law.abs_mean_bound _ fun _ => hf.truncate a l _
  have h₂ := W.back_gap hn t V.slot a (box j) x (g := g) (hf.truncate a l)
  have hc (i) (hi : i ∈ box l) : owner n i ∈ box (l+1) :=
    owner_box hn (mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp hi).trans (Nat.le_mul_of_pos_left _ hn)))
  have h₃ : |W.exteriorBack hn t V.slot a j x y anchor g -
      W.back hn t V.slot a (box j) x g| ≤ Reach.budget (l+1+1) (box j) (box j) :=
    h.exterior a hl hc (cut_reads a l f) (fun _ => hf.size _) x y anchor
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp h₃]

theorem exterior_unit_limit (h : W.Follows V hn t) (a : P.menu.A) (hf : BoxUnit w f)
    (x y : Site → P.menu.A) (anchor : ∀ j : ℕ, ↥(box (n*(j+2))) → P.menu.A) :
    Tendsto (fun j => W.exteriorBack hn t V.slot a j x y (anchor j) f) atTop
      (𝓝 (W.reverse hn t V.slot a f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr w.pos.le) w.decay
  obtain ⟨l,hl⟩ := (hp.eventually_lt_const (show 0 < ε/4 by positivity)).exists
  filter_upwards [eventually_ge_atTop (l+1), (Reach.budget_limit (l+1+1)).eventually_lt_const
    (show 0 < ε/4 by positivity), Metric.tendsto_nhds.mp (h.reverse_limit a hf x) (ε/4)
      (by positivity)] with j hj hb hv
  apply (dist_triangle _ (W.back hn t V.slot a (box j) x f) _).trans_lt
  rw [Real.dist_eq _ (W.back _ _ _ _ _ _ _)]
  exact (add_lt_add_of_le_of_lt (h.exterior_gap a hf hj x y (anchor j)) hv).trans
    (by linarith only [hl,hb])

theorem exterior_limit (h : W.Follows V hn t) (a : P.menu.A) (hf : BoxBound w C f)
    (x y : Site → P.menu.A) (anchor : ∀ j : ℕ, ↥(box (n*(j+2))) → P.menu.A) :
    Tendsto (fun j => W.exteriorBack hn t V.slot a j x y (anchor j) f) atTop
      (𝓝 (W.reverse hn t V.slot a f x)) := by
  rw [h.reverse_scale a hf]
  refine ((h.exterior_unit_limit a hf.normalize x y anchor).const_mul C).congr fun j => ?_
  unfold exteriorBack
  dsimp only
  rw [← Law.mean_const_mul]
  exact congrArg (Law.mean _) (funext fun _ => hf.scale _)

end Follows
end UniqueCFT.Report.Allowed
end
