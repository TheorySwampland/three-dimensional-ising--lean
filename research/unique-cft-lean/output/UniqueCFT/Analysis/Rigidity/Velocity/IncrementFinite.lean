module

public import UniqueCFT.Analysis.Rigidity.Velocity.IncrementLimit
import Mathlib.Tactic.Positivity

/-! Finite feasibility at arbitrarily small absolute errors gives one
motion on the whole set. Neither the tested points nor a bound for
their number enter the resulting speed constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Increment

open Filter
open scoped Classical Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {S : Set E} {L m : ℝ}

def Approx (F : E → ℝ) (S : Set E) (L m ε : ℝ) (V : E → E) : Prop :=
  ‖V 0‖ ≤ ε ∧
  (∀ x ∈ S, ∀ y ∈ S, ‖V y-V x-L • (y-x)‖ ≤ (L-m)*‖y-x‖ + ε) ∧
  ∀ x ∈ S, -ε ≤ fderiv ℝ F x (V x)

def FiniteTests (F : E → ℝ) (S : Set E) (L m : ℝ) : Prop :=
  ∀ s : Finset E, (s : Set E) ⊆ S → 0 ∈ s →
    ∀ ε > (0:ℝ), ∃ V : E → E, Approx F s L m ε V

theorem of_finite (h₀ : 0 ∈ S) (h : FiniteTests F S L m) :
    ∃ V : E → E, V 0 = 0 ∧
      (∀ x ∈ S, ∀ y ∈ S, Increment L m x y (V x) (V y)) ∧
      ∀ x ∈ S, 0 ≤ fderiv ℝ F x (V x) := by
  let l : Filter (Finset E × ℕ) := atTop ×ˢ atTop
  let s (i : Finset E × ℕ) := insert 0 (i.1.filter (· ∈ S))
  let ε (i : Finset E × ℕ) := 1 / ((i.2:ℝ)+1)
  have he : Tendsto ε l (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp tendsto_snd
  have hs (i) : (s i : Set E) ⊆ S := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact h₀
    exact (Finset.mem_filter.mp hy).2
  choose U hU using fun i => h (s i) (hs i) (Finset.mem_insert_self _ _) (ε i)
    (by unfold ε; positivity)
  have hm (x : E) (hx : x ∈ S) : ∀ᶠ i in l, x ∈ s i := by
    have hf : Tendsto (Prod.fst : Finset E × ℕ → Finset E) l atTop := tendsto_fst
    filter_upwards [hf.eventually (eventually_ge_atTop ({x} : Finset E))] with i hi
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi (Finset.mem_singleton_self _),hx⟩)
  refine limit h₀ he U (squeeze_zero_norm (fun i => (hU i).1) he) ?_ ?_
  · intro x hx y hy
    filter_upwards [hm x hx,hm y hy] with i h₁ h₂
    exact (hU i).2.1 _ h₁ _ h₂
  intro x hx
  filter_upwards [hm x hx] with i h₁
  exact (hU i).2.2 _ h₁

theorem sequence (h₀ : 0 ∈ S) (U : ℕ → E → E)
    (h : ∀ n > (0:ℕ), Approx F S L m (1 / (n:ℝ)) (U n)) :
    ∃ V : E → E, V 0 = 0 ∧
      (∀ x ∈ S, ∀ y ∈ S, Increment L m x y (V x) (V y)) ∧
      ∀ x ∈ S, 0 ≤ fderiv ℝ F x (V x) := by
  have he : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine limit h₀ he U ?_ (fun x hx y hy => ?_) (fun x hx => ?_)
  · exact squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun i hi => (h i hi).1) he
  · exact (eventually_gt_atTop 0).mono fun i hi => (h i hi).2.1 x hx y hy
  exact (eventually_gt_atTop 0).mono fun i hi => (h i hi).2.2 x hx

end UniqueCFT.Rigidity.Velocity.Increment
end
