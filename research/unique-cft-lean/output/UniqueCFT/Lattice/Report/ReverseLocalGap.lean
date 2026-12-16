module

public import UniqueCFT.Lattice.Report.ReverseBound
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Uniform approximation of a full posterior by the finite observation
of a box. The error bound is independent of the input lattice width. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Allowed.Follows

open QFTModel.Ising3D Filter Radial Response.Block
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n m k : ℕ} {W : Allowed P s} {V : Allowed P (s*n)} {hn : 0 < n}
    {t C : ℝ} {w : Weight} {f : (Site → P.menu.A) → ℝ} {S : Finset Site}
    (h : W.Follows V hn t) (a : P.menu.A)

include h in
theorem reverse_local_gap (hf : BoxBound w C f) (hr : Reads S f) (x : Site → P.menu.A)
    (hc : ∀ i ∈ S, owner n i ∈ box k) (hm : k ≤ m) :
    |W.back hn t V.slot a (box m) x f - W.reverse hn t V.slot a f x| ≤
      C * Reach.budget (k+1) (box m) (box m) := by
  let g := fun z => f z / C
  have hg : Reads S g := fun z y hz => congrArg (· / C) (hr z y hz)
  have he (O : Finset Site) :
      W.back hn t V.slot a O x f = C * W.back hn t V.slot a O x g := by
    unfold back
    dsimp only
    rw [← Law.mean_const_mul]
    exact (congrArg (Law.mean _) (funext fun _ => hf.scale _)).symm
  rw [he,h.reverse_scale a hf,←mul_sub,abs_mul,abs_of_nonneg hf.nonneg]
  apply mul_le_mul_of_nonneg_left _ hf.nonneg
  refine le_of_tendsto ((tendsto_const_nhds.sub (h.reverse_limit a hf.normalize x)).abs) ?_
  filter_upwards [eventually_subset_box (box m)] with j hj
  exact h.back_tail a hm (Finset.Subset.refl _) hj (fun _ _ => rfl) hc hg hf.normalize.size

include h in
theorem reverse_box_gap (hf : BoxBound w C f) (x : Site → P.menu.A) {l : ℕ}
    (hc : ∀ i ∈ box l, owner n i ∈ box k) (hm : k ≤ m) :
    |W.back hn t V.slot a (box m) x f - W.reverse hn t V.slot a f x| ≤
      C * (2 * w.value⁻¹ ^ l + Reach.budget (k+1) (box m) (box m)) := by
  have he : W.back hn t V.slot a (box m) x f =
      C * W.back hn t V.slot a (box m) x (fun z => f z / C) := by
    unfold back
    dsimp only
    rw [← Law.mean_const_mul]
    exact (congrArg (Law.mean _) (funext fun _ => hf.scale _)).symm
  rw [he,h.reverse_scale a hf,←mul_sub,abs_mul,abs_of_nonneg hf.nonneg]
  apply mul_le_mul_of_nonneg_left _ hf.nonneg
  refine le_of_tendsto ((tendsto_const_nhds.sub (h.reverse_limit a hf.normalize x)).abs) ?_
  filter_upwards [eventually_ge_atTop m] with j hj
  exact h.middle a hf.normalize hm hc (x := x) (y := x) (fun _ _ => rfl) le_rfl hj

end UniqueCFT.Report.Allowed.Follows
end
