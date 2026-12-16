module

public import UniqueCFT.Lattice.Report.Arc.Separation.Spatial
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The loss in the extent is absorbed into a higher separation
power on the anchored spatial scale. The resulting majorant is
summable on the three-dimensional lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius mem_box_iff_latticeRadius_le box_card_cast)
open scoped Classical

theorem Scale.Bound.diagonal {ι : Type*} {s : Scale ι} {f : ι → ℝ}
    (h : s.Bound f) (he : s.gap = s.extent) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, s.gap i ^ N * |f i| ≤ C := by
  obtain ⟨Q,hQ⟩ := h
  obtain ⟨C,hC,hc⟩ := hQ (Q+N)
  refine ⟨C,hC,fun i => ?_⟩
  have ht := hc i
  rw [pow_add,mul_assoc,←he,mul_comm C] at ht
  exact le_of_mul_le_mul_left ht (pow_pos (s.gap_pos i) _)

private theorem site_test (n : ℕ) :
    ((box n).card : ℝ) * (1 / (1+(n:ℝ))^5) ≤ 8 * (1 / ((n+1:ℕ):ℝ)^2) := by
  rw [show ((box n).card : ℝ) = (2*(n:ℝ)+1)^3 from box_card_cast n,
    Nat.cast_succ,add_comm (n:ℝ)]
  have h₁ : (2*(n:ℝ)+1)^3 ≤ (2*(1+(n:ℝ)))^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 1/(1+(n:ℝ))^5)).trans_eq ?_
  rw [mul_pow,show (2:ℝ)^3 = 8 by norm_num,show (5:ℕ) = 3+2 by rfl,pow_add,mul_assoc,
    ←mul_div_assoc,mul_div_mul_left _ _ (by positivity)]

private theorem block_sum :
    Summable (fun n : ℕ => ((box n).card:ℝ) * (1 / (1+(n:ℝ))^5)) := by
  have hp := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
  exact Summable.of_nonneg_of_le (fun _ => by positivity) site_test (hp.mul_left 8)

private theorem site_count (f : ℕ → ℝ) (hp : ∀ i, 0 ≤ f i)
    (hsum : Summable (fun n => ((box n).card:ℝ) * f n)) :
    Summable (fun i : Site => f (latticeRadius i)) := by
  let X := Σ n : ℕ, ↥(box n)
  let g (u : X) := f u.1
  have hs : Summable g := by
    apply (summable_sigma_of_nonneg (fun _ => hp _)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable, hsum.congr fun n => ?_⟩
    simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  let j : Site → X := fun i =>
    ⟨latticeRadius i,⟨i,mem_box_iff_latticeRadius_le.mpr le_rfl⟩⟩
  exact hs.comp_injective (show Function.Injective j from
    fun _ _ h => congrArg (fun u : X => u.2.val) h)

theorem lattice_sum :
    Summable (fun i : Site => (1:ℝ)/(1+(latticeRadius i:ℝ))^5) :=
  site_count (fun n => (1:ℝ)/(1+(n:ℝ))^5) (fun _ => by positivity) block_sum

theorem summable_sites {f : Site → ℝ} (h : spatial.Bound f) : Summable f := by
  obtain ⟨C,_,hc⟩ := h.diagonal rfl 5
  refine (lattice_sum.mul_left C).of_norm_bounded (fun i => ?_)
  rw [Real.norm_eq_abs,←mul_div_assoc,mul_one,le_div_iff₀' (by positivity)]
  exact hc i

theorem summable_control {f : ℕ → Site → ℝ}
    (h : (spatial.pull Prod.snd).Bound (fun z : ℕ × Site => f z.1 z.2)) :
    ∃ b : Site → ℝ, Summable b ∧ ∀ j i, |f j i| ≤ b i := by
  obtain ⟨C,_,hc⟩ := h.diagonal rfl 5
  refine ⟨_,lattice_sum.mul_left C,fun j i => ?_⟩
  rw [←mul_div_assoc,mul_one,le_div_iff₀' (by positivity)]
  exact hc (j,i)

end UniqueCFT.Report.Arc.Separation
end
