module

public import UniqueCFT.Lattice.Report.Arc.Envelope
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A summable polynomial majorant for all translated changes. The
cardinality of a ball suffices, avoiding a separate count of shells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Path

open QFTModel.Ising3D Null
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius mem_box_iff_latticeRadius_le box_card_cast)

def scale (j : Site) : ℝ := 1 + (latticeRadius j : ℝ)

theorem scale_one (j : Site) : 1 ≤ scale j := by simp [scale]

theorem scale_pos (j : Site) : 0 < scale j := zero_lt_one.trans_le (scale_one j)

def tail (j : Site) : ℝ := 1 / scale j ^ 5

private theorem card_bound (n : ℕ) :
    ((box n).card:ℝ) * (1/(1+(n:ℝ))^5) ≤ 8 * spare n := by
  rw [show ((box n).card : ℝ) = (2*(n:ℝ)+1)^3 from box_card_cast n,spare]
  have h := pow_le_pow_left₀ (by positivity)
    (show 2*(n:ℝ)+1 ≤ 2*(1+(n:ℝ)) by linarith) 3
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq
    (by rw [mul_pow]; field_simp; norm_num)

private theorem sigma_tail {α : ℕ → Type} [∀ n, Fintype (α n)]
    (h : ∀ n, (Fintype.card (α n):ℝ) * (1/(1+(n:ℝ))^5) ≤ 8 * spare n) :
    Summable (fun u : Σ n : ℕ, α n => (1:ℝ)/(1+(u.1:ℝ))^5) := by
  apply (summable_sigma_of_nonneg (fun _ => by positivity)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  refine Summable.of_nonneg_of_le (fun n => tsum_nonneg (fun _ => by positivity)) ?_
    (spare_sum.mul_left 8)
  intro n
  simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact h n

theorem tail_summable : Summable tail := by
  let X := Σ n : ℕ, ↥(box n)
  let f (u : X) : ℝ := 1 / (1+(u.1:ℝ))^5
  have hs : Summable f := by
    apply sigma_tail (α := fun n => ↥(box n))
    intro n
    rw [Fintype.card_coe]
    exact card_bound n
  let j : Site → X := fun i =>
    ⟨latticeRadius i,⟨i,mem_box_iff_latticeRadius_le.mpr le_rfl⟩⟩
  change Summable (f ∘ j)
  exact hs.comp_injective (show Function.Injective j from
    fun _ _ he => congrArg (fun u : X => u.2.val) he)

theorem majorize (j : Site) {x C : ℝ} (h : scale j ^ 5 * x ≤ C) :
    x ≤ C * tail j := by
  rw [tail,← mul_div_assoc,mul_one,le_div_iff₀ (pow_pos (scale_pos j) _),mul_comm]
  exact h

end UniqueCFT.Report.Arc.Path
end
