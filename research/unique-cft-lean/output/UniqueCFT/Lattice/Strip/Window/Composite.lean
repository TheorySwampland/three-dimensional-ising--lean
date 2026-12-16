module

public import UniqueCFT.Lattice.Strip.Window.AlongCuts

/-! A finite chain of local likelihoods can be evaluated on one
subsequence. Each earlier block is added to the conditioning record.
The blocks may overlap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D

namespace Likelihood

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : CriticalState} {σ : ℕ → Ω → (PlaneSite → Bool)}
    {S T E F : ℕ → Finset PlaneSite}

theorem AlongRatio.empty (ν : CriticalState) (μ : Measure Ω) (σ : ℕ → Ω → (PlaneSite → Bool))
    (E F : ℕ → Finset PlaneSite) : AlongRatio ν μ σ (fun _ => ∅) E F := by
  intro k _
  have hr (A B : Finset PlaneSite) (x : PlaneSite → Bool) :
      ratio (planeLaw ν) ∅ A B x = 1 := by
    simp only [ratio, given, Finset.empty_union, div_self (mass_pos (positive_planeLaw ν) _ _).ne',
      div_one]
  refine ⟨id, strictMono_id, fun _ => 1, ?_, .of_forall fun _ => zero_lt_one⟩
  intro ε hε
  simpa only [Function.comp_apply, hr, edist_self, Set.ofPred_false,
    not_le.mpr hε, measure_empty] using (tendsto_const_nhds (x := (0 : ENNReal)) (f := atTop (α := ℕ)))

theorem AlongRatio.congr (h : AlongRatio ν μ σ S E F)
    (he : ∀ᶠ n in atTop, S n = T n) : AlongRatio ν μ σ T E F := by
  intro k hk
  obtain ⟨l, hl, ht⟩ := h k hk
  refine ⟨l, hl, ht.congr ?_⟩
  filter_upwards [(hk.comp hl).tendsto_atTop.eventually he] with n hn
  exact .of_forall fun x => congrArg
    (fun A => ratio (planeLaw ν) A (E (k (l n))) (F (k (l n))) (σ (k (l n)) x)) hn

variable [IsFiniteMeasure μ]

theorem AlongRatio.chain (h : AlongRatio ν μ σ S E F)
    (g : AlongRatio ν μ σ T (fun n => S n ∪ E n) F)
    (hm : ∀ n, Measurable (σ n)) : AlongRatio ν μ σ (fun n => S n ∪ T n) E F := by
  let f (n : ℕ) (x : Ω) := ratio (planeLaw ν) (S n) (E n) (F n) (σ n x)
  have h₁ := Extracts.and h g (retained_limit μ f)
  apply h₁.map
  intro k hk
  have m (A B : Finset PlaneSite) (n : ℕ) :=
    (measurable_ratio (planeLaw ν) A B (F n)).comp (hm n)
  have hu := hk.1.mul hk.2 (fun n =>
    ((m (S (k n)) (E (k n)) (k n)).mul (m (T (k n)) (S (k n) ∪ E (k n)) (k n))).aestronglyMeasurable)
  exact hu.congr (.of_forall fun n => .of_forall fun x =>
    (Likelihood.chain (positive_planeLaw ν) (S (k n)) (T (k n)) (E (k n)) (F (k n))
      (σ (k n) x)).symm)

/-- A uniform small-block statement, with an arbitrary conditioning
record, yields the full statement for a finite union. -/
theorem AlongRatio.biUnion {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (A : ι → ℕ → Finset PlaneSite) (hm : ∀ n, Measurable (σ n))
    (h : ∀ i ∈ I, ∀ W, AlongRatio ν μ σ (A i) W F) :
    AlongRatio ν μ σ (fun n => I.biUnion (fun i => A i n)) E F := by
  induction I using Finset.induction_on with
  | empty => simpa using AlongRatio.empty ν μ σ E F
  | @insert i I hi ih =>
    have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine (hs.chain (h i (Finset.mem_insert_self _ _) _) hm).congr (.of_forall ?_)
    intro n
    rw [Finset.biUnion_insert, Finset.union_comm]

end Likelihood

end UniqueCFT.StripWindow
end
