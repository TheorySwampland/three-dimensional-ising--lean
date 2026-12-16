module

public import UniqueCFT.Lattice.PlaneMixedBound
public import UniqueCFT.Entropy.MatrixEventual
public import UniqueCFT.Entropy.PlaneCutLimit

/-!
# Mixed readings from the separated variational comparisons

All finite matrices are the actual measured critical spin states.
Product domination follows from physical separation. The inner and
outer test comparisons are separate inputs describing the continuum
limit, and are not inferred from convergence of spin cylinders.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Mutual Entropy.Kosaki MeasureTheory Filter Set
open QFTModel.Ising3D (CriticalState)
open scoped Topology

/-- The two variational comparisons needed for one separated reading.
Disjointness records identify the tensor factors of the finite matrix. -/
def MixedComparison (ν : CriticalState) (A L B R : ℕ → Finset PlaneSite) (v : ℝ) : Prop :=
  ∃ (ha : ∀ n, Disjoint (A n) (L n)) (hb : ∀ n, Disjoint (B n) (R n))
    (hd : ∀ n, Disjoint (A n ∪ L n) (B n ∪ R n)) (G : ℝ → ℝ),
      v = entropyIntegral G ∧
      AEStronglyMeasurable (integrand G) (volume.restrict (Ioi 0)) ∧
      (∀ t : ℝ, 0 < t → 1 / (1 + t) ≤ G t) ∧
      InnerComparison (fun n => mixedJoint (planeLaw ν) (ha n) (hb n) (hd n)) G ∧
      OuterComparison (fun n => mixedJoint (planeLaw ν) (ha n) (hb n) (hd n)) G

variable {ν : CriticalState} {A L B R : ℕ → Finset PlaneSite}
    {a : ℕ → ℝ} {ω : ℕ → Circle × ℂ} {M D v : ℝ}

open PulseWord.Algebra in
theorem MixedComparison.of_trials
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q : VonNeumannAlgebra H} (hΩ : ‖Ω‖ = 1)
    (ha : ∀ n, Disjoint (A n) (L n)) (hb : ∀ n, Disjoint (B n) (R n))
    (hd : ∀ n, Disjoint (A n ∪ L n) (B n ∪ R n))
    (hi : InnerTrials (fun n => mixedJoint (planeLaw ν) (ha n) (hb n) (hd n)) Ω P Q)
    (ho : OuterTrials (fun n => mixedJoint (planeLaw ν) (ha n) (hb n) (hd n)) Ω P Q) :
    MixedComparison ν A L B R (mutualInfo Ω P Q) :=
  ⟨ha, hb, hd, resolvent Ω P Q, rfl,
    (integrand_continuous hΩ P Q).aestronglyMeasurable measurableSet_Ioi,
    fun _ ht => resolvent_lower hΩ P Q ht,
    hi.comparison (fun _ => mixedJoint_posSemidef _ _ _ _), ho.comparison hΩ⟩

theorem MixedComparison.tendsto (h : MixedComparison ν A L B R v)
    (hD : 0 < D) (ha : Tendsto a atTop (𝓝 0)) (ha₀ : ∀ᶠ n in atTop, 0 < a n)
    (hsep : ∀ᶠ n in atTop, PlaneSeparated M D (a n) (ω n) (A n ∪ L n) (B n ∪ R n)) :
    Tendsto (fun n => mixedInfo (planeLaw ν) (A n) (L n) (B n) (R n)) atTop (𝓝 v) := by
  obtain ⟨h₁, h₂, hd, G, rfl, hm, hp, hi, ho⟩ := h
  obtain ⟨η, C, hη, _, hc⟩ := exists_planeSeparatedBound ν M hD
  have hb : ∀ᶠ n in atTop,
      ProductBound (mixedJoint (planeLaw ν) (h₁ n) (h₂ n) (hd n)) C := by
    filter_upwards [hsep, ha₀, ha.eventually_le_const hη] with n hs ha' hn
    exact hc.mixed ha' hn hs (h₁ n) (h₂ n) (hd n)
  have ht := matrix_info_tendsto_eventually
    (fun n => mixedJoint_posSemidef (planeLaw ν) (h₁ n) (h₂ n) (hd n))
    (fun n => trace_mixedJoint (planeLaw ν) (h₁ n) (h₂ n) (hd n)) hb hm hp hi ho
  simpa only [info_mixedJoint] using ht

namespace Record

/-- A comparison for either choice of the second endpoint. -/
def PairedComparison (e : Endpoint) (ν : CriticalState) (A L B R : ℕ → Finset PlaneSite)
    (v : ℝ) : Prop :=
  match e with
  | .quantum => MixedComparison ν A L B R v
  | .record => MixedComparison ν A L (fun _ => ∅) (fun n => R n ∪ B n) v

/-- The four comparisons for a fixed positive width. -/
def FourComparisons (e : Endpoint) (ν : CriticalState) (A L B R : ℕ → Finset PlaneSite)
    (q : ℝ) : Prop :=
  ∃ x y z w : ℝ, q = x - y - z + w ∧
    PairedComparison e ν A L B R x ∧ MixedComparison ν A L (fun _ => ∅) R y ∧
    PairedComparison e ν (fun _ => ∅) L B R z ∧
    MixedComparison ν (fun _ => ∅) L (fun _ => ∅) R w

variable {e : Endpoint}

theorem PairedComparison.tendsto (h : PairedComparison e ν A L B R v)
    (hD : 0 < D) (ha : Tendsto a atTop (𝓝 0)) (ha₀ : ∀ᶠ n in atTop, 0 < a n)
    (hsep : ∀ᶠ n in atTop, PlaneSeparated M D (a n) (ω n) (A n ∪ L n) (B n ∪ R n)) :
    Tendsto (fun n => e.paired (planeLaw ν) (A n) (L n) (B n) (R n)) atTop (𝓝 v) := by
  cases e with
  | quantum => exact MixedComparison.tendsto h hD ha ha₀ hsep
  | record =>
    refine MixedComparison.tendsto (M := M) (ω := ω) h hD ha ha₀ ?_
    filter_upwards [hsep] with n hn
    rwa [Finset.empty_union, Finset.union_comm (R n)]

theorem FourComparisons.limits (h : FourComparisons e ν A L B R v)
    (hD : 0 < D) (ha : Tendsto a atTop (𝓝 0)) (ha₀ : ∀ᶠ n in atTop, 0 < a n)
    (hsep : ∀ᶠ n in atTop, PlaneSeparated M D (a n) (ω n) (A n ∪ L n) (B n ∪ R n)) :
    e.FourLimits (planeLaw ν) atTop A L B R v := by
  obtain ⟨x, y, z, w, rfl, hx, hy, hz, hw⟩ := h
  refine ⟨x, y, z, w, rfl, hx.tendsto hD ha ha₀ hsep,
    hy.tendsto (ω := ω) (M := M) hD ha ha₀ ?_,
    hz.tendsto (ω := ω) (M := M) hD ha ha₀ ?_,
    hw.tendsto (ω := ω) (M := M) hD ha ha₀ ?_⟩
  · filter_upwards [hsep] with n hn
    rw [Finset.empty_union]
    exact hn.mono (Finset.Subset.refl _) Finset.subset_union_right
  · filter_upwards [hsep] with n hn
    rw [Finset.empty_union]
    exact hn.mono Finset.subset_union_right (Finset.Subset.refl _)
  · filter_upwards [hsep] with n hn
    rw [Finset.empty_union, Finset.empty_union]
    exact hn.mono Finset.subset_union_right Finset.subset_union_right

end Record
end UniqueCFT
end
