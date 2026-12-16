module

public import UniqueCFT.Lattice.Strip.Critical
import Mathlib.Tactic.Linarith

/-! The residual strip term at a fixed physical width is bounded by
the reciprocal radius, uniformly in the reciprocal mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Isolated

open Entropy Entropy.Sweep QFTModel.Ising3D Filter Set

theorem stripRate_bdd (ν : CriticalState) :
    BddAbove (stripRate (planeEntropy ν) '' Ioi 0) :=
  planeStripRate_bounded ν

theorem exists_strip_bound (ν : CriticalState) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ → ℝ}, Tendsto N atTop atTop →
      ∀ {R e : ℝ}, 0 < e → e < R → ∀ᶠ n in atTop,
        N n * stripGap (planeEntropy ν) (2*(N n*R)-N n*e) ≤ C/R := by
  obtain ⟨C,hc,ht⟩ := planeStripGap_uniform ν
  refine ⟨C,hc.le,?_⟩
  intro N hN R e he hr
  have hR := he.trans hr
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  let w := 2*(N n*R) - N n*e
  have hw : N n*R ≤ w := by
    unfold w
    linarith only [mul_le_mul_of_nonneg_left hr.le hn.le]
  have hp := (mul_pos hn hR).trans_le hw
  rw [le_div_iff₀ hR,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hw (planeStripGap_nonneg ν hp)).trans (ht w hp)

end UniqueCFT.Isolated
end
