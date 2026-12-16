module

public import UniqueCFT.Model.Report.Null.Correlation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Simultaneous support, essential bound and rapid norm error of
finite partial sums on the magnetic side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (Ambient boundedSeries sumSeries localSpace inside outside packetRadius)
open scoped Classical RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {i : P.menu.I} {n : ℕ} {hn : 0 < n}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {K : Kernel P.menu.A} {R Δ A B r : ℝ} {k : ℕ} {S : Finset Site}

open _root_.UniqueCFT.Radial (localSpace_mono)

theorem early_series (u : boundedSeries μ) (k : ℕ) :
    (∑ j ∈ Finset.range (k/40), u.val j) ∈ localSpace μ (inside ((k:ℝ)/4)) := by
  refine Submodule.sum_mem _ fun j hj => localSpace_mono μ ?_ (u.property.1 j)
  have hh : (j+1)*40 ≤ k := by rw [Finset.mem_range] at hj; omega
  have he : ((j:ℝ)+1)*40 ≤ (k:ℝ) := by exact_mod_cast hh
  have hle : packetRadius j ≤ (k:ℝ)/4 := by unfold packetRadius; linarith only [he]
  exact fun _ hz => lt_of_lt_of_le hz hle

theorem series_bound (u : boundedSeries μ) :
    ∃ A : ℝ, 0 < A ∧ ∀ T : Finset ℕ, ∀ᵐ X ∂μ.toMeasure, |(∑ j ∈ T,u.val j) X| ≤ A := by
  obtain ⟨b,hb,hs⟩ := u.property.2
  have hp (j) : 0 ≤ b j := (hb j).exists.elim fun _ h => (abs_nonneg _).trans h
  have ht : Summable b := by simpa only [pow_zero,one_mul] using hs 0
  have hpos : 0 ≤ ∑' j, b j := tsum_nonneg hp
  refine ⟨1+∑' j, b j,by positivity,fun T => ?_⟩
  have he : ∀ᵐ X ∂μ.toMeasure, |(∑ j ∈ T, u.val j) X| ≤ ∑ j ∈ T, b j := by
    induction T using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 μ.toMeasure] with X hX
      rw [Finset.sum_empty,hX,Pi.zero_apply,abs_zero,Finset.sum_empty]
    | @insert j U hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj]
      filter_upwards [Lp.coeFn_add (u.val j) (∑ l ∈ U, u.val l),hb j,ih] with X he h₁ h₂
      rw [he,Pi.add_apply]
      exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  filter_upwards [he] with X hX
  exact (hX.trans (ht.sum_le_tsum _ fun j _ => hp j)).trans (le_add_of_nonneg_left zero_le_one)

theorem series_tail (u : boundedSeries μ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, (1+(k:ℝ))^d *
      ‖(∑' j,u.val j) - ∑ j ∈ Finset.range (k/40), u.val j‖ ≤ C := by
  obtain ⟨b,hb,hs⟩ := u.property.2
  have hp (j) : 0 ≤ b j := (hb j).exists.elim fun _ h => (abs_nonneg _).trans h
  refine rapid_field_tail (fun N => ?_) d
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun j => mul_le_mul_of_nonneg_left (ambient_bound (hp j) (hb j)) (by positivity)) (hs N)

end UniqueCFT.Report.Null
end
