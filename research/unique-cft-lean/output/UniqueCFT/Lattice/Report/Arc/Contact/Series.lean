module

public import UniqueCFT.Lattice.Report.Arc.Contact.Scale
public import UniqueCFT.Lattice.Report.Arc.WeightLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A spatial series with uniform rapid control in the combined
radius and distance converges to zero in every localized gauge.
Pointwise summation suffices to identify its coefficients. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Contact

open QFTModel.Ising3D Null Separation Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical Topology

variable {B Y : Type} [CommRing B] [Algebra ℝ B] {n : ℕ}
    {X : ℕ → Local B Y} {E : Index → Local B Y}

theorem weight_decay (hn : 2 ≤ n) {g : Index → ℝ} (hg : (size n).Bound g) :
    Tendsto (fun j => ∑' i, |g (j,i)|) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := hg.diagonal rfl 5
  let v := fun i => C*((1:ℝ)/(1+(latticeRadius i:ℝ))^5)
  have hs : Summable v := lattice_sum.mul_left C
  have hc (j : ℕ) (i : Site) : ‖|g (j,i)|‖ ≤ v i := by
    unfold v
    rw [Real.norm_eq_abs,abs_abs,←mul_div_assoc,mul_one,le_div_iff₀' (by positivity)]
    have hl : 1+(latticeRadius i:ℝ) ≤ (size n).gap (j,i) := by
      change _ ≤ (size n).extent (j,i)
      rw [extent]
      exact add_le_add le_rfl (le_add_of_nonneg_left (by positivity))
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl _) (abs_nonneg _)).trans
      (hb (j,i))
  have ht (i : Site) : Tendsto (fun j => |g (j,i)|) atTop (𝓝 0) := by
    obtain ⟨D,_,hd⟩ := hg.diagonal rfl 1
    refine squeeze_zero (fun j => abs_nonneg _) ?_ ((tendsto_const_nhds (x := D)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (Rigidity.Profile.base_one hn)))
    intro j
    rw [le_div_iff₀' (scale_pos hn _)]
    have hl : (n:ℝ)^j ≤ (size n).gap (j,i) := by
      change _ ≤ (size n).extent (j,i)
      rw [extent]
      exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
        (le_add_of_nonneg_left zero_le_one)
    exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans (by simpa only [pow_one] using hd (j,i))
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun j i => |g (j,i)|) (g := fun _ => (0:ℝ)) hs ht (.of_forall hc)

theorem series_limit (hn : 2 ≤ n) (he : (size n).Rows E)
    (hs : ∀ j (l : B →ₗ[ℝ] ℝ) (x : Site → Y),
      HasSum (fun i => l (eval x (E (j,i)))) (l (eval x (X j))))
    (l : B →ₗ[ℝ] ℝ) (p : ℕ) :
    Tendsto (fun j => gauge p (coefficient l (X j))) atTop (𝓝 0) := by
  let F := fun j i => coefficient l (E (j,i))
  refine squeeze_zero (fun j => apply_nonneg _ _) ?_ (weight_decay hn (he l p))
  intro j
  have hb : spatial.Bound (fun i => gauge p (F j i)) := by
    refine ⟨0,fun N => ?_⟩
    obtain ⟨C,hC,h⟩ := (he l p).diagonal rfl N
    refine ⟨C,hC,fun i => ?_⟩
    rw [pow_zero,mul_one]
    have hl : spatial.gap i ≤ (size n).gap (j,i) := by
      change 1+(latticeRadius i:ℝ) ≤ (size n).extent (j,i)
      rw [extent]
      exact add_le_add le_rfl (le_add_of_nonneg_left (by positivity))
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (spatial.gap_pos i).le hl _)
      (abs_nonneg _)).trans (h _)
  have hsum := summable_sites hb
  have hu : (coefficient l (X j)).val = pointSum (F j) := by
    funext x
    have ht := hs j l x
    simp only [eval_coefficient] at ht
    exact ht.tsum_eq.symm
  refine gauge_le _ _ (tsum_nonneg (fun _ => abs_nonneg _)) fun z => ?_
  rw [hu]
  have hh := (pointSum_probe hsum z).mul_left (z.weight^p)
  rw [←abs_of_nonneg (pow_nonneg z.positive.le p),←abs_mul,←Real.norm_eq_abs,
    ←hh.tsum_eq]
  refine (norm_tsum_le_tsum_norm hh.summable.norm).trans
    (hh.summable.norm.tsum_le_tsum (fun i => ?_) hsum.abs)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg z.positive.le _)]
  exact (gauge_bound p _ z).trans (le_abs_self _)

end UniqueCFT.Report.Arc.Contact
end
