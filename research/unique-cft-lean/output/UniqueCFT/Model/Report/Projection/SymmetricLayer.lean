module

public import UniqueCFT.Model.Report.Projection.Spectrum
public import UniqueCFT.Lattice.Report.Spatial.LayerMean
public import UniqueCFT.Lattice.Report.Spatial.LayerNorm
public import UniqueCFT.Lattice.Report.Spatial.CubeAction

/-! A symmetric neutral vector is a norm-convergent sum of local
densities invariant under both the spin flip and the entire cubic
group. Taking the group average preserves the exponential rate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open Filter QFTModel.Ising3D Spatial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Radial.Weight} {a : P.menu.A} {D : Radial.Step P n w a}
    {u : Radial.Space P.menu.A}

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

theorem symmetric_layers (v : Radial.Space P.menu.A) (hl : D.Layers u)
    (he : D.evenDerivative u v = v) (G : MenuAction Cube.action P.menu)
    (hg : ∀ g, (Cube.action.relabel G.act g).Symmetric w v) :
    ∃ V : ℕ → (Site → P.menu.A) → ℝ, ∃ C γ : ℝ, 0 ≤ C ∧ 0 ≤ γ ∧ γ < 1 ∧
      (∀ m, Reads (box m) (V m)) ∧ (∀ m y, V m (P.menu.flip ∘ y) = V m y) ∧
      (∀ m g x, V m ((Cube.action.relabel G.act g).table x) = V m x) ∧
      (∀ m y, |V m y| ≤ C*γ^m) ∧
      ∀ l, ‖v - ∑ m ∈ Finset.range l, bracket w a (V m)‖ ≤ C*γ^l := by
  obtain ⟨V,C,γ,hC,hγ,hγ',hr,hf,hb,ht⟩ := hl v
  rw [he] at ht
  have hv : Tendsto (fun l => ∑ m ∈ Finset.range l, bracket w a (V m)) atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun l =>
      (norm_sub_rev _ _).trans_le (ht l)) ?_
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ hγ').const_mul C
  let L := G.meanPull w a
  have hL : L v = v := G.meanPull_fixed w a v fun g =>
    (Cube.action.relabel G.act g).pull_fixed (hg g) hr hv
  have hm (m : ℕ) : bracket w a (G.meanLayer (V m)) = L (bracket w a (V m)) :=
    G.meanLayer_bracket w a (hr m) (mul_nonneg hC (pow_nonneg hγ m)) (hb m)
  refine ⟨fun m => G.meanLayer (V m),max C (‖L‖*C),γ,hC.trans (le_max_left _ _),hγ,hγ',
    fun m => G.meanLayer_reads (hr m),fun m => G.meanLayer_even (hf m),
    fun _ => G.meanLayer_fixed,?_,?_⟩
  · exact fun m y => (G.meanLayer_bound (hb m) y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hγ _))
  intro l
  simp_rw [hm]
  rw [← map_sum,← hL,← map_sub]
  exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (ht l) (norm_nonneg _)).trans
    ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (pow_nonneg hγ _))))

end UniqueCFT.Report.Projection
end
