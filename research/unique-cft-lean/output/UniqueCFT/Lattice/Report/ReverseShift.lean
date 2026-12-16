module

public import UniqueCFT.Lattice.Report.ReverseBackShift
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! A shifted box exhausts the same full output lattice. Uniform loss
of dependence on the outer record makes the posterior limit independent
of the exhaustion, and hence equivariant under block translations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Allowed.Follows

open QFTModel.Ising3D Filter Radial Response.Block
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le eventually_subset_box)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {W : Allowed P s} {V : Allowed P (s*n)} {hn : 0 < n}
    {t B C : ℝ} {w v : Weight} {f : (Site → P.menu.A) → ℝ}
    (h : W.Follows V hn t) (a : P.menu.A)

include h

theorem reverse_exhaust {O : ℕ → Finset Site} (ho : Tendsto O atTop atTop)
    (hf : BoxUnit w f) (x : Site → P.menu.A) :
    Tendsto (fun m => W.back hn t V.slot a (O m) x f) atTop
      (𝓝 (W.reverse hn t V.slot a f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr w.pos.le) w.decay
  obtain ⟨l,hl⟩ := (hp.eventually_le_const (show 0 < ε/8 by positivity)).exists
  have hc (j) (hj : j ∈ box l) : owner n j ∈ box (l+1) :=
    owner_box hn (mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp hj).trans (Nat.le_mul_of_pos_left _ hn)))
  obtain ⟨k,hk,hb⟩ := ((eventually_ge_atTop (l+1)).and
    ((Reach.budget_limit (l+1+1)).eventually_le_const (show 0 < ε/4 by positivity))).exists
  filter_upwards [ho.eventually (eventually_ge_atTop (box k)),eventually_subset_box (box k),
      Metric.tendsto_nhds.mp (h.reverse_limit a hf x) (ε/2) (by positivity)] with m h₁ h₂ hd
  let g := f ∘ cut a l
  have hu := W.back_gap hn t V.slot a (O m) x (g := g) (hf.truncate a l)
  have hv := W.back_gap hn t V.slot a (box m) x (g := g) (hf.truncate a l)
  have hw := h.back_tail a hk (O := O m) (O' := box m) (x := x) (y := x) h₁ h₂
    (fun _ _ => rfl) hc (cut_reads a l f) (fun _ => hf.size _)
  have hg : |W.back hn t V.slot a (O m) x f - W.back hn t V.slot a (box m) x f| ≤ ε/2 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hu,abs_le.mp hv,abs_le.mp hw,hl,hb]
  exact (dist_triangle _ (W.back hn t V.slot a (box m) x f) _).trans_lt
    ((add_lt_add_of_le_of_lt ((Real.dist_eq _ _).trans_le hg) hd).trans_eq (add_halves ε))

theorem bound_exhaust {O : ℕ → Finset Site} (ho : Tendsto O atTop atTop)
    (hf : BoxBound w C f) (x : Site → P.menu.A) :
    Tendsto (fun m => W.back hn t V.slot a (O m) x f) atTop
      (𝓝 (W.reverse hn t V.slot a f x)) := by
  rw [h.reverse_scale a hf]
  refine ((h.reverse_exhaust a ho hf.normalize x).const_mul C).congr fun m => ?_
  unfold back
  dsimp only
  rw [← Law.mean_const_mul]
  exact congrArg (Law.mean _) (funext fun _ => hf.scale _)

theorem reverse_shift (i : Site) (x : Site → P.menu.A)
    (hf : BoxBound w C f) (hg : BoxBound v B (fun z => f (Projection.shift (n • i) z))) :
    W.reverse hn t V.slot a (fun z => f (Projection.shift (n • i) z)) x =
      W.reverse hn t V.slot a f (Projection.shift i x) := by
  have ht : Tendsto (fun m => (box m).image (· + i)) atTop atTop := by
    refine tendsto_atTop.2 fun J => ?_
    filter_upwards [eventually_subset_box (J.image (· - i))] with m hm j hj
    exact Finset.mem_image.mpr ⟨j-i,hm (Finset.mem_image_of_mem _ hj),sub_add_cancel j i⟩
  exact tendsto_nhds_unique ((h.bound_exhaust a ht hg x).congr fun m =>
    W.back_shift hn t V.slot a (box m) i x f) (h.bound_limit a hf _)

end UniqueCFT.Report.Allowed.Follows
end
