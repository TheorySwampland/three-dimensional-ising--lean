module

public import UniqueCFT.Lattice.Report.Lift.Series
import Mathlib.Tactic.Linarith

/-! Choosing a single increasing sequence of widths for countably many
bounded observations. On diagonal widths the distances to each fixed
continuous approximation converge in the ordinary scalar sense. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory Filter QFTModel.Ising3D
open scoped Topology Classical

theorem diagonal {ι : Type} [Countable ι] [Nonempty ι] {p : ℕ → ℕ → Prop}
    (hp : ∀ j, ∀ᶠ k in atTop, p j k) {d : ι → ℕ → ℕ → ℝ} {b : ι → ℕ → ℝ}
    (hd : ∀ i j, Tendsto (d i j) atTop (𝓝 (b i j))) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ j, p j (t j)) ∧
      ∀ i, Tendsto (fun j => d i j (t j) - b i j) atTop (𝓝 0) := by
  obtain ⟨f,hf⟩ := exists_surjective_nat ι
  obtain ⟨e,_,he,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have h (j : ℕ) : ∀ᶠ k in atTop, p j k ∧
      ∀ i ∈ Finset.range (j+1), dist (d (f i) j k) (b (f i) j) < e j :=
    (hp j).and ((eventually_all_finset _).mpr fun i _ =>
      Metric.tendsto_nhds.mp (hd (f i) j) _ (he j))
  choose N hN using fun j => eventually_atTop.mp (h j)
  let t := fun j => (∑ k ∈ Finset.range (j+1), N k) + j
  have hm : StrictMono t := by
    apply strictMono_nat_of_lt_succ
    intro j
    unfold t
    rw [Finset.sum_range_succ _ (j+1)]
    omega
  have hn (j : ℕ) : N j ≤ t j :=
    (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans (Nat.le_add_right _ _)
  refine ⟨t,hm,fun j => (hN j _ (hn j)).1,?_⟩
  intro i
  obtain ⟨l,rfl⟩ := hf i
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ ht
  filter_upwards [eventually_ge_atTop l] with j hj
  rw [Real.dist_eq,sub_zero,← Real.dist_eq]
  exact ((hN j _ (hn j)).2 l (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).le

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {s : ℕ → ℕ}

theorem Width.diagonal (w : Width ν p μ s) {ι : Type} [Countable ι] [Nonempty ι]
    {g : ι → ℕ → TemperedField → ℝ} {f : ι → TemperedField → ℝ}
    (hc : ∀ i j, Continuous (g i j)) (hb : ∀ i j X, |g i j X| ≤ 1)
    (ht : ∀ i, ∀ᵐ X ∂μ.toMeasure, Tendsto (fun j => g i j X) atTop (𝓝 (f i X)))
    {q : ℕ → ℕ → Prop} (hq : ∀ j, ∀ᶠ k in atTop, q j k) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ j, q j (t j)) ∧ ∀ i m,
      Tendsto (fun j => ∫ σ, |g i j (lattice ν p (s (t j)) σ) -
        g i m (lattice ν p (s (t j)) σ)| ∂ν.val.toMeasure)
        atTop (𝓝 (∫ X, |f i X - g i m X| ∂μ.toMeasure)) := by
  let D := fun (a : ι × ℕ) j X => |g a.1 j X - g a.1 a.2 X|
  have hD (a : ι × ℕ) (j : ℕ) : Continuous (D a j) :=
    ((hc _ _).sub (hc _ _)).abs
  have hB (a : ι × ℕ) (j : ℕ) (X : TemperedField) : |D a j X| ≤ 2 := by
    simp only [D,abs_abs]
    exact (abs_sub _ _).trans ((add_le_add (hb _ _ _) (hb _ _ _)).trans_eq (by norm_num))
  obtain ⟨t,tm,tq,td⟩ := Lift.diagonal hq fun a j => w.test (hD a j) (hB a j)
  refine ⟨t,tm,tq,fun i m => ?_⟩
  have hh : Tendsto (fun j => ∫ X, D (i,m) j X ∂μ.toMeasure) atTop
      (𝓝 (∫ X, |f i X - g i m X| ∂μ.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2)
      (fun j => (hD _ j).aestronglyMeasurable) (integrable_const 2)
      (fun j => .of_forall (fun X => ?_)) ?_
    · rw [Real.norm_eq_abs]; exact hB _ _ _
    filter_upwards [ht i] with X hx
    exact (hx.sub_const _).abs
  simpa only [D,sub_add_cancel,zero_add] using (td (i,m)).add hh

end UniqueCFT.Report.Lift
end
