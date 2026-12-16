module

public import UniqueCFT.Lattice.Transfer.Limit
public import UniqueCFT.Entropy.Transfer.Observation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Building finite observations from the same magnetic coupling

The second component of the density input is independent of the first. To
recover the observed table we also evaluate the second label on the first
copy. Almost sure stabilization then gives its entrywise joint probabilities.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Entropy.Transfer QFTModel.Ising3D
open scoped Classical Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : CriticalState} {A B : ℕ → Finset Site} {P Q : Type}

def firstSample (Z : Copies μ ν) (n : ℕ) (ω : Ω) := (Z.sample n ω).1

omit [IsProbabilityMeasure μ] in
theorem firstSample_law (Z : Copies μ ν) (n : ℕ) :
    MeasurePreserving (firstSample Z n) μ ν.val.toMeasure :=
  measurePreserving_fst.comp (Z.law n)

theorem Copies.coarse_limit (Z : Copies μ ν)
    (p : ∀ n, Pattern (A n) → P) (q : ∀ n, Pattern (B n) → Q)
    {x : Ω → P} {y : Ω → Q}
    (he : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      p n (readPattern (A n) (firstSample Z n ω)) = x ω ∧
      q n (readPattern (B n) (firstSample Z n ω)) = y ω)
    (i : P) (j : Q) :
    Tendsto (fun n => coarse (pair ν.val (A n) (B n)) (p n) (q n) i j) atTop
      (𝓝 (∫ ω, if x ω = i ∧ y ω = j then (1 : ℝ) else 0 ∂μ)) := by
  let F n (a : Pattern (A n)) (b : Pattern (B n)) : ℝ :=
    if p n a = i ∧ q n b = j then 1 else 0
  let u n (ω : SpinConfiguration) := F n (readPattern (A n) ω) (readPattern (B n) ω)
  have hm (n : ℕ) : Measurable (u n) := measurable_test _ _ _
  have ht := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n ω => u n (firstSample Z n ω))
    (f := fun ω => if x ω = i ∧ y ω = j then (1 : ℝ) else 0)
    (fun _ => (1 : ℝ))
    (fun n => ((hm n).comp (firstSample_law Z n).measurable).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun ω => by
      unfold u F
      split <;> simp)
    (by
      filter_upwards [he] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω] with n hn
      simp only [u, F, hn.1, hn.2])
  refine ht.congr fun n => ?_
  rw [← integral_map (firstSample_law Z n).measurable.aemeasurable
    (hm n).aestronglyMeasurable, (firstSample_law Z n).map_eq]
  exact integral_cell ν.val (A n) (B n) (p n) (q n) i j

/-- Finite labels stabilize simultaneously in the joint sample and in
the independent copies. -/
structure Labels (Z : Copies μ ν) (A B : ℕ → Finset Site) where
  P : Type
  Q : Type
  [firstFinite : Fintype P]
  [secondFinite : Fintype Q]
  first : ∀ n, Pattern (A n) → P
  second : ∀ n, Pattern (B n) → Q
  x : Ω → P
  y : Ω → Q
  jointY : Ω → Q
  stable : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
    first n (readPattern (A n) (Z.sample n ω).1) = x ω ∧
    second n (readPattern (B n) (Z.sample n ω).2) = y ω ∧
    second n (readPattern (B n) (Z.sample n ω).1) = jointY ω

attribute [instance] Labels.firstFinite Labels.secondFinite

def Labels.reading {Z : Copies μ ν} (l : Labels Z A B) : Reading (Z.draw ν A B) where
  P := l.P
  Q := l.Q
  first := l.first
  second := l.second
  x := l.x
  y := l.y
  stabilizes := l.stable.mono fun _ h => h.mono fun _ hn => ⟨hn.1, hn.2.1⟩
  table i j := ∫ ω, if l.x ω = i ∧ l.jointY ω = j then 1 else 0 ∂μ
  converges := Z.coarse_limit l.first l.second
    (l.stable.mono fun _ h => h.mono fun _ hn => ⟨hn.1, hn.2.2⟩)

end UniqueCFT.Transfer
end
