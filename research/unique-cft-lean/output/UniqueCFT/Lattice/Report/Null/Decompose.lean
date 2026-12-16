module

public import UniqueCFT.Lattice.Report.Null.Localized
public import UniqueCFT.Lattice.Report.ReverseLimit
import Mathlib.Analysis.PSeries
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A fixed linear decomposition of every rapidly localized
observable. Each slice uses one finite box. A single majorant of
the slices has all polynomial moments summable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D Filter Radial
open scoped Topology

variable {A : Type} (a : A) (f : ↥(localized A))

private theorem box_step {n : ℕ} {i : Site} (hi : i ∈ box n) : i ∈ box (n+1) :=
  ConstructiveQFT.Model.Ising3D.ScalingLimit.mem_box_iff_latticeRadius_le.mpr
    ((ConstructiveQFT.Model.Ising3D.ScalingLimit.mem_box_iff_latticeRadius_le.mp hi).trans
      (Nat.le_succ _))

def slice (a : A) (j : ℕ) : ↥(localized A) →ₗ[ℝ] ((Site → A) → ℝ) where
  toFun f x := match j with
    | 0 => f.val (cut a 0 x)
    | n+1 => f.val (cut a (n+1) x) - f.val (cut a n x)
  map_add' f g := by
    funext x
    cases j with
    | zero => rfl
    | succ j => exact add_sub_add_comm _ _ _ _
  map_smul' c f := by
    funext x
    cases j with
    | zero => rfl
    | succ j => exact (mul_sub c (f.val (cut a (j+1) x)) (f.val (cut a j x))).symm

theorem slice_zero (x : Site → A) : slice a 0 f x = f.val (cut a 0 x) := rfl

theorem slice_succ (j : ℕ) (x : Site → A) :
    slice a (j+1) f x = f.val (cut a (j+1) x) - f.val (cut a j x) := rfl

theorem slice_reads (a : A) (j : ℕ) (f : ↥(localized A)) : Reads (box j) (slice a j f) := by
  cases j with
  | zero => exact cut_reads a 0 f.val
  | succ j =>
    intro x y he
    have he' : ∀ i ∈ box j, x i = y i := fun i hi => he i (box_step hi)
    exact congrArg₂ (· - ·) (cut_reads a (j+1) f.val x y he) (cut_reads a j f.val x y he')

private def boundSeq (j : ℕ) := sSup (Set.range fun x => |slice a j f x|)

private theorem slice_majorant (j : ℕ) (x : Site → A) : |slice a j f x| ≤ boundSeq a f j := by
  obtain ⟨C,_,hb,_⟩ := localized_iff.mp f.property 0
  apply le_csSup _ (Set.mem_range_self x)
  refine ⟨C+C,?_⟩
  rintro _ ⟨y,rfl⟩
  cases j with
  | zero => exact (hb _).trans (le_add_of_nonneg_right ((abs_nonneg _).trans (hb y)))
  | succ j => exact (abs_sub _ _).trans (add_le_add (hb _) (hb _))

private theorem boundSeq_summable (p : ℕ) :
    Summable (fun j : ℕ => (1+(j:ℝ))^p * boundSeq a f j) := by
  obtain ⟨C,hC,_,hc⟩ := localized_iff.mp f.property (p+2)
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity)
    ((abs_nonneg _).trans (slice_majorant a f _ (fun _ => a)))) ?_ (hs.mul_left (2^p*C))
  intro j
  have ht : boundSeq a f (j+1) ≤ C/(1+(j:ℝ))^(p+2) := by
    apply csSup_le ⟨_,Set.mem_range_self (fun _ => a)⟩
    rintro _ ⟨x,rfl⟩
    dsimp only
    rw [slice_succ]
    exact (le_div_iff₀' (by positivity)).mpr (hc _ _ _ (fun i hi =>
      (cut_box a (j+1) x (box_step hi)).trans (cut_box a j x hi).symm))
  have h₁ : 1 + ((j+1:ℕ):ℝ) ≤ 2*(1+(j:ℝ)) := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ p) ht
    ((abs_nonneg _).trans (slice_majorant a f _ (fun _ => a))) (by positivity)).trans_eq ?_
  rw [Nat.cast_add,Nat.cast_one,add_comm (j:ℝ),pow_add,mul_pow]
  field_simp

theorem slice_bound : ∃ b : ℕ → ℝ,
    (∀ p : ℕ, Summable (fun j : ℕ => (1+(j:ℝ))^p * b j)) ∧
    ∀ j x, |slice a j f x| ≤ b j :=
  ⟨boundSeq a f,boundSeq_summable a f,slice_majorant a f⟩

theorem partial_slice (m : ℕ) (x : Site → A) :
    ∑ j ∈ Finset.range (m+1), slice a j f x = f.val (cut a m x) := by
  induction m with
  | zero => rw [Finset.sum_range_one,slice_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,slice_succ,add_sub_cancel]

theorem slice_sum (x : Site → A) : HasSum (fun j => slice a j f x) (f.val x) := by
  obtain ⟨b,hs,hb⟩ := slice_bound a f
  have hh : Summable b := by simpa using hs 0
  have hv := hh.of_norm_bounded (f := fun j => slice a j f x)
    (fun j => (Real.norm_eq_abs _).trans_le (hb j x))
  obtain ⟨C,_,_,hc⟩ := localized_iff.mp f.property 1
  have ht : Tendsto (fun m => f.val (cut a m x)) atTop (𝓝 (f.val x)) := by
    have hi : Tendsto (fun n : ℕ => 1 + (n:ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
        (tendsto_natCast_atTop_atTop (R := ℝ))
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_)
      ((tendsto_const_nhds (x := C)).div_atTop hi)
    rw [Real.dist_eq]
    have he := hc m (cut a m x) x (fun _ hi => cut_box a m x hi)
    rw [pow_one] at he
    exact (le_div_iff₀' (by positivity)).mpr he
  have he := tendsto_nhds_unique
    ((tendsto_add_atTop_iff_nat 1).mpr hv.hasSum.tendsto_sum_nat)
    (ht.congr fun m => (partial_slice a f m x).symm)
  exact he ▸ hv.hasSum

end UniqueCFT.Report.Null
end
