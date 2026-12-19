module

public import StressTensor.IsingIII.DoubleCone.Causal.Future
public import StressTensor.IsingIII.DoubleCone.Differential.Smooth
public import StressTensor.IsingIII.DoubleCone.Region.Domain

/-! Uniform future separation of two compact sets of directions.
A large positive time parameter is chosen before the insertion points. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Delay

open Matrix Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open scoped Topology

/-- Image of the unit time direction under the real chart differential. -/
def D (z : Point 2) : Point 2 := scale z • (L z).mulVec ![1, 0, 0]

theorem D_future {z : Point 2} (hz : z ∈ cone) : D z ∈ openFutureCone 2 :=
  scale_L_time_future (d_pos hz)

open scoped Matrix.Norms.Elementwise in
theorem continuousAt_D {z : Point 2} (hz : z ∈ cone) : ContinuousAt D z := by
  have hm : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ => M.mulVec ![1, 0, 0]) :=
    continuous_id.matrix_mulVec continuous_const
  exact (contDiffAt_scale (d_pos hz)).continuousAt.smul
    (hm.continuousAt.comp (contDiffAt_L (d_pos hz)).continuousAt)

private theorem isOpen_future : IsOpen (openFutureCone 2) := by
  have h : Continuous (square : Point 2 → ℝ) := by
    rw [show (square : Point 2 → ℝ) = _ from funext square_coordinates]
    fun_prop
  change IsOpen ({v : Point 2 | 0 < v 0} ∩ {v | square v < 0})
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter (isOpen_lt h continuous_const)

private theorem positive_smul {r : ℝ} (hr : 0 < r) {v : Point 2} (hv : v ∈ openFutureCone 2) :
    r • v ∈ openFutureCone 2 :=
  ⟨mul_pos hr hv.1, (square_scale r v).trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_pos hr) hv.2)⟩

/-- A fixed large coefficient dominates every offset in a second compact
set simultaneously, including noncausal offsets. -/
theorem eventually_future {K B : Set (Point 2)} (hc : IsCompact K) (hk : K ⊆ cone)
    (hb : IsCompact B) :
    ∀ᶠ t : ℝ in atTop, ∀ y ∈ K, ∀ b ∈ B, t • D y - b ∈ openFutureCone 2 := by
  have he : ∀ᶠ r : ℝ in 𝓝 0, ∀ p ∈ K ×ˢ B, D p.1 - r • p.2 ∈ openFutureCone 2 := by
    apply (hc.prod hb).eventually_forall_of_forall_eventually
    intro p hp
    have h := hk hp.1
    have hf : ContinuousAt (fun z : ℝ × Point 2 × Point 2 => D z.2.1 - z.1 • z.2.2) (0,p) :=
      ((continuousAt_D h).comp (f := fun z : ℝ × Point 2 × Point 2 => z.2.1)
        (x := ((0 : ℝ), p)) (continuous_fst.comp continuous_snd).continuousAt).sub
        (continuous_fst.smul (continuous_snd.comp continuous_snd)).continuousAt
    exact hf (isOpen_future.mem_nhds (by simpa using D_future h))
  filter_upwards [tendsto_inv_atTop_zero.eventually he, eventually_gt_atTop 0] with t ht ht' y hy b hb'
  have hm := positive_smul ht' (ht (y,b) ⟨hy,hb'⟩)
  simpa only [smul_sub, smul_inv_smul₀ ht'.ne'] using hm

end StressTensor.IsingIII.DoubleCone.Delay
end
