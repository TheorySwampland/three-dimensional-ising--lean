module

public import UniqueCFT.Lattice.Report.Spatial.LayerPull
public import UniqueCFT.Lattice.Report.Cylinder

/-! Symmetric limits of translated insertions are fixed by the
normalized pullback, even when the reference letter moves. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Relabel

open QFTModel.Ising3D Radial Projection Filter
open scoped Classical Topology

variable {Y : Type} [Fintype Y] (r : Relabel Y) {w : Weight} {a : Y}
    {v : Space Y} {V : ℕ → (Site → Y) → ℝ}

private def trivial (Y : Type) : Relabel Y :=
  spin id (fun _ => rfl)

private theorem trivial_bracket {m : ℕ} {F : (Site → Y) → ℝ} (hf : Reads (box m) F) :
    (trivial Y).pull w a (bracket w a F) = bracket w a F := by
  let _ : Nonempty Y := ⟨a⟩
  obtain ⟨f,he⟩ := hf.factor
  have hb (x : Site → Y) : |F x| ≤ ‖f‖ := by
    rw [he]
    exact norm_le_pi_norm f ((box m).restrict x)
  have hd := hf.cube_decay (norm_nonneg f) hb w
  have hz (x : Site → Y) : read w (Function.update x 0 a) (bracket w a F) = 0 := by
    rw [hd.read_bracket w.cube_decay]
    simp only [change,Function.update_idem,sub_self,tsum_zero]
  apply lp.ext
  funext n y
  rw [pull_apply,hd.bracket_apply w.cube_decay]
  have hi (x : Site → Y) : (trivial Y).table x = x := rfl
  simp only [hi,hz,sub_zero,hd.read_bracket w.cube_decay]
  rfl

set_option synthInstance.maxHeartbeats 100000 in
theorem pull_fixed (hv : r.Symmetric w v) (hV : ∀ m, Reads (box m) (V m))
    (ht : Tendsto (fun l => ∑ m ∈ Finset.range l, bracket w a (V m)) atTop (𝓝 v)) :
    r.pull w a v = v := by
  have he (x : Site → Y) : read w (r.table x) v - read w (r.table (Function.update x 0 a)) v =
      read w ((trivial Y).table x) v - read w ((trivial Y).table (Function.update x 0 a)) v := by
    have e := hv x (x 0) a
    rw [table_zero_change,table_zero_change,Function.update_eq_self] at e
    exact e
  trans (trivial Y).pull w a v
  · apply lp.ext
    funext n y
    rw [pull_apply,pull_apply]
    simp only [he]
  apply tendsto_nhds_unique (((trivial Y).pull w a).continuous.continuousAt.tendsto.comp ht)
  refine ht.congr fun l => ?_
  rw [Function.comp_apply,map_sum]
  exact Finset.sum_congr rfl fun m _ => (trivial_bracket (hV m)).symm

end UniqueCFT.Report.Null.Relabel
end
