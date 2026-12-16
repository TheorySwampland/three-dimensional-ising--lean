module

public import UniqueCFT.Lattice.Strip.Window.GermExterior
public import UniqueCFT.Lattice.Strip.Window.GermVolume
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Positivity

/-! Localization of planar records with escaping remote parts. For
each fixed physical region we recover the vector on the lattice.
A slow diagonal keeps the recovery, while all bounded windows see
only the limiting region. Strong convergence for such readings uses
the uniform estimate on distant spins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open Set Filter Metric MeasureTheory QFTModel.Ising3D Likelihood Entropy.Kosaki
open UniqueCFT.Transfer
open Narrow (CurveCover)
open scoped Classical Topology

private theorem slow_diagonal {E : Type*} [MetricSpace E] {u : ℕ → ℕ → E} {x : E}
    (hu : ∀ k, Tendsto (u k) atTop (𝓝 x)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ Tendsto (fun n => u (k n) n) atTop (𝓝 x) := by
  let ε (j : ℕ) := 1 / ((j : ℝ) + 1)
  let good (n j : ℕ) := dist (u j n) x < ε j
  have hg (j : ℕ) : ∀ᶠ n in atTop, good n j :=
    Metric.tendsto_nhds.mp (hu j) _ (by unfold ε; positivity)
  let k (n : ℕ) := Nat.findGreatest (good n) n
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    filter_upwards [eventually_ge_atTop j, hg j] with n hn hj
    exact Nat.le_findGreatest hn hj
  have hd : Tendsto (fun n => ε (k n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
  refine ⟨k, hk, Metric.tendsto_nhds.mpr fun d hd' => ?_⟩
  filter_upwards [hg 0, hd.eventually_lt_const hd'] with n hn he
  exact lt_trans (show good n (k n) from Nat.findGreatest_spec (Nat.zero_le _) hn) he

variable {a : ℕ → ℝ} {S V : ℕ → Finset PlaneSite} {U : Set ℂ}
    {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}

theorem LocalRead.limit_frontier (h : LocalRead a S U (frontier U))
    (r : UniqueCFT.Transfer.Realization ν p a μ) (hf : CurveCover (frontier U)) :
    GermLimit (bulkMap μ) (germSpace μ U)
      (fun n => spinSpace (r.measure n) (lifted S n)) := by
  have he : region U (frontier U) = closure U := union_eq_left.mpr frontier_subset_closure
  have hp : germSpace μ (region U (frontier U)) = germSpace μ U := by
    rw [he, germSpace, Coupling.localGerm_closure, germSpace]
  intro u x hu
  simpa only [hp] using h.limit r isClosed_frontier hf Subset.rfl (x := x) (u := u) hu

/-- Strong localization under eventual agreement on every fixed disk.
The outer regions may have arbitrary diameter. -/
theorem Exhausts.localize (hv : Exhausts a V)
    (r : UniqueCFT.Transfer.Realization ν p a μ) (hf : CurveCover (frontier U))
    {W : ℕ → Set ℂ} (hw : ∀ k, CurveCover (frontier (W k)))
    (he : ∀ m : ℕ, ∀ᶠ k in atTop, ∀ z ∈ closedBall (0 : ℂ) (m : ℝ), z ∈ W k ↔ z ∈ U)
    {x : Lp ℝ 2 μ.toMeasure} (hx : ∀ k, x ∈ germSpace μ (W k)) :
    x ∈ germSpace μ U := by
  let S (k n : ℕ) := (V n).filter fun i => planarPoint (a n) i ∈ W k
  have hs (k : ℕ) : LocalRead a (S k) (W k) (frontier (W k)) := by
    intro m d _
    filter_upwards [hv m] with n hn
    intro i hi _
    exact Finset.mem_filter.trans (and_iff_right (hn i hi))
  let u (k n : ℕ) := (spinSpace (r.measure n) (lifted (S k) n)).starProjection (bulkMap μ x)
  have hu (k : ℕ) : Tendsto (u k) atTop (𝓝 (bulkMap μ x)) :=
    GermLimit.recovery ((hs k).limit_frontier r (hw k)) x (hx k)
  obtain ⟨k,hk,hu'⟩ := slow_diagonal hu
  have hm : LocalRead a (fun n => S (k n) n) U (frontier U) := by
    intro m d _
    filter_upwards [hv m, hk.eventually (he m)] with n hn he'
    intro i hi _
    exact Finset.mem_filter.trans ((and_iff_right (hn i hi)).trans (he' _ hi))
  have ht := hm.limit_frontier r hf (x := x) (u := fun _ => bulkMap μ x) tendsto_const_nhds
  exact Submodule.starProjection_eq_self_iff.mp
    ((bulkMap μ).injective (tendsto_nhds_unique ht hu'))

end UniqueCFT.StripWindow.Germ
end
