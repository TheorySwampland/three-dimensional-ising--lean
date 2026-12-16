module

public import UniqueCFT.Lattice.Report.Arc.WeightLimit

/-! Combining a finite list of series under separate cutoffs.
The bounds are uniform in the point and variation probes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Filter
open scoped Classical Topology

variable {Y ι : Type} [Nonempty Y] [Fintype ι] {p : ℕ}

theorem series_weight_limit (X : ↥(localized Y)) (F : ι → Site → ↥(localized Y))
    (χ : ι → ℕ → Site →₀ ℝ) (hf : ∀ i, Summable (fun z => gauge p (F i z)))
    (hχ : ∀ i, TendsOne (χ i)) (he : ∀ x, X.val x = ∑ i, pointSum (F i) x) :
    Tendsto (fun j => gauge p (X - ∑ i, weigh (χ i j) (F i))) atTop (𝓝 0) := by
  choose b hb hd using fun i => weight_limit (hf i) (hχ i)
  let B := fun j => ∑ i, b i j
  have ht : Tendsto B atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun i _ => hb i
  refine squeeze_zero (fun _ => apply_nonneg _ _) (fun j => ?_) ht
  have hp (i : ι) : 0 ≤ b i j :=
    (mul_nonneg (pow_nonneg (Probe.positive _).le _) (abs_nonneg _)).trans
      (hd i j (.point (Classical.choice inferInstance)))
  refine gauge_le _ _ (Finset.sum_nonneg fun i _ => hp i) fun z => ?_
  have he' : (X - ∑ i, weigh (χ i j) (F i)).val =
      ∑ i, (pointSum (F i) - (weigh (χ i j) (F i)).val) := by
    rw [Submodule.coe_sub,Submodule.coe_sum,Finset.sum_sub_distrib]
    exact congrArg (· - _) (funext fun x => by rw [Finset.sum_apply]; exact he x)
  rw [he',map_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (pow_nonneg z.positive.le _)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hd i j z

end UniqueCFT.Report.Arc
end
