module

public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Order.Filter.Curry
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-! Local residual boundedness for a curried limit of continuous real
functions. Neither inner limits nor a common diagonal sequence of indices
are required. The two eventual quantifiers remain in their original order. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Radial

open Filter Topology
open scoped Topology

theorem curry_neBot {α β : Type*} (l : Filter α) (m : Filter β) [l.NeBot] [m.NeBot] :
    (l.curry m).NeBot := by
  refine ⟨fun he => ?_⟩
  have h := eventually_curry_iff.mp (eventually_false_iff_eq_bot.mpr he)
  obtain ⟨_,hh⟩ := h.exists
  exact hh.exists.choose_spec

abbrev double : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

variable {X : Type*} [TopologicalSpace X]

private theorem eventually_baire {P : ℕ → X → Prop}
    (h : ∀ n, BaireMeasurableSet {x | P n x}) :
    BaireMeasurableSet {x | ∀ᶠ n in atTop, P n x} := by
  rw [show {x | ∀ᶠ n in atTop, P n x} = ⋃ k, ⋂ n ≥ k, {x | P n x} by
    ext x; simp only [Set.mem_ofPred_eq,eventually_atTop,Set.mem_iUnion,Set.mem_iInter]]
  exact BaireMeasurableSet.iUnion fun _ => .iInter fun n => .iInter fun _ => h n

theorem residual_bound [BaireSpace X] [Nonempty X] (F : ℕ × ℕ → X → ℝ) (G : X → ℝ)
    (hc : ∀ i, Continuous (F i))
    (ht : ∀ x, Tendsto (fun i => F i x) double (𝓝 (G x))) :
    ∃ (B : ℝ) (U : Set X), 0 ≤ B ∧ IsOpen U ∧ U.Nonempty ∧
      ∀ᵇ x, x ∈ U → |G x| ≤ B := by
  have : double.NeBot := curry_neBot _ _
  let A (k : ℕ) := {x | ∀ᶠ i in double, |F i x| ≤ (k : ℝ)}
  have hm (k : ℕ) : BaireMeasurableSet (A k) := by
    change BaireMeasurableSet {x | ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      |F (n,m) x| ≤ (k : ℝ)}
    refine eventually_baire fun n => eventually_baire fun m => ?_
    exact BaireMeasurableSet.of_compl
      (isClosed_le (hc (n,m)).abs continuous_const).isOpen_compl.baireMeasurableSet
  choose U hopen he using fun k => (hm k).residualEq_isOpen
  have hall : ∀ᵇ x, ∀ k, x ∈ A k ↔ x ∈ U k :=
    eventually_countable_forall.mpr fun k => he k
  obtain ⟨x,hx⟩ := (dense_of_mem_residual hall).nonempty
  obtain ⟨k,hk⟩ := exists_nat_gt |G x|
  have hx' : x ∈ A k := (ht x).abs.eventually_le_const hk
  refine ⟨k,U k, Nat.cast_nonneg _,hopen k,⟨x,(hx k).mp hx'⟩,?_⟩
  filter_upwards [hall] with y hy hu
  exact le_of_tendsto (ht y).abs ((hy k).mpr hu)

theorem residual_translation [BaireSpace X] {U : Set X} (ho : IsOpen U) (hn : U.Nonempty)
    {P : X → Prop} (hp : ∀ᵇ x, x ∈ U → P x) (e : ℕ → X ≃ₜ X)
    (ht : ∀ x, Tendsto (fun n => e n x) atTop (𝓝 x)) :
    ∃ x, P x ∧ ∃ n, P (e n x) := by
  have he : ∀ᵇ x, ∀ n, e n x ∈ U → P (e n x) :=
    eventually_countable_forall.mpr fun n =>
      (tendsto_residual_of_isOpenMap (e n).continuous (e n).isOpenMap).eventually hp
  obtain ⟨x,hx,h₁,h₂⟩ := (dense_of_mem_residual (hp.and he)).inter_open_nonempty U ho hn
  obtain ⟨n,h⟩ := ((ht x).eventually (ho.mem_nhds hx)).exists
  exact ⟨x,h₁ hx,n,h₂ n h⟩

end StressTensor.Lower.Radial
end
