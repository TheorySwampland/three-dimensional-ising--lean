module

public import UniqueCFT.Entropy.Plane
public import UniqueCFT.Entropy.MatrixContinuity
public import UniqueCFT.Entropy.SubmodularInfo
import Mathlib.Tactic.Linarith

/-!
# Finite purity and exterior information

A pure square-root vector on a finite volume has equal entropy on
complementary subsets. The mutual information with the exterior of a
larger region therefore has a limit expressed entirely in terms of three
fixed finite regions. This argument takes no differences of infinite
entropies and requires no claim of purity for an infinite local net.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Matrix Filter MeasureTheory
open scoped Topology

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))

/-- Entropy on a subset of the finite volume U in the pure state obtained
by taking the square root of its joint probability distribution. -/
def finiteEntropy (U s : Finset ι) : ℝ := entropy (reduction ν s (U \ s))

omit [DecidableEq ι] in
theorem amplitude_swap (s t : Finset ι) : amplitude ν t s = (amplitude ν s t)ᴴ := by
  ext x y
  simp only [amplitude, Matrix.of_apply, Matrix.conjTranspose_apply, star_trivial,
    Set.inter_comm (cylinder x)]

theorem entropy_reduction_swap (s t : Finset ι) :
    entropy (reduction ν s t) = entropy (reduction ν t s) := by
  rw [reduction, reduction, amplitude_swap ν s t, Matrix.conjTranspose_conjTranspose,
    entropy_mul_comm]

theorem finiteEntropy_pure (U : Finset ι) : PureOn (finiteEntropy ν U) U := by
  intro s t hd hu
  have h₁ : U \ s = t := by
    rw [← hu]
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, Finset.disjoint_right.mp hd h⟩⟩
  have h₂ : U \ t = s := by
    rw [← hu]
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h, Finset.disjoint_left.mp hd h⟩⟩
  rw [finiteEntropy, finiteEntropy, h₁, h₂, entropy_reduction_swap]

@[simp] theorem finiteEntropy_empty (U : Finset ι) : finiteEntropy ν U ∅ = 0 := by
  have h := reduction_posSemidef ν ∅ (U \ ∅)
  have ht := reduction_trace ν ∅ (U \ ∅)
  exact le_antisymm (by simpa [finiteEntropy, Pattern] using entropy_le_log_card h ht)
    (entropy_nonneg h ht)

/-- Entropies of fixed regions converge along the full net of finite volumes. -/
theorem tendsto_finiteEntropy (s : Finset ι) :
    Tendsto (fun U => finiteEntropy ν U s) atTop (𝓝 (regionEntropy ν s)) :=
  tendsto_entropy (tendsto_reduction ν s)
    (Eventually.of_forall fun _ => (reduction_posSemidef ν _ _).isHermitian)
    (localState_posSemidef ν s).isHermitian

variable {s t U : Finset ι}

/-- An exact identity on every volume containing the larger region. -/
theorem finiteEntropy_exterior (hst : s ⊆ t) (htU : t ⊆ U) :
    cmi (finiteEntropy ν U) s ∅ (U \ t) =
      finiteEntropy ν U s + finiteEntropy ν U t - finiteEntropy ν U (t \ s) := by
  have h₁ := finiteEntropy_pure ν U t (U \ t) disjoint_sdiff_self_right
    (Finset.union_sdiff_of_subset htU)
  have hd : Disjoint (s ∪ U \ t) (t \ s) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_sdiff_self_right,
      disjoint_sdiff_self_left.mono_right Finset.sdiff_subset⟩
  have hu : s ∪ U \ t ∪ t \ s = U := by
    calc
      _ = s ∪ t \ s ∪ U \ t := by ac_rfl
      _ = U := by rw [Finset.union_sdiff_of_subset hst, Finset.union_sdiff_of_subset htU]
  have h₂ := finiteEntropy_pure ν U _ _ hd hu
  simp only [cmi, Finset.union_empty, Finset.empty_union, finiteEntropy_empty, sub_zero, ← h₁, h₂]

/-- A finite-volume entropy estimate passes through any exhaustion and
any varying family of laws for which the fixed local matrices converge. -/
theorem tendsto_exterior_of_finiteEntropy {α : Type*} {l : Filter α}
    (ν' : α → ProbabilityMeasure (ι → Bool)) (U' : α → Finset ι)
    (hU : Tendsto U' l atTop) (hst : s ⊆ t)
    (h : ∀ A : Finset ι, Tendsto (fun i => finiteEntropy (ν' i) (U' i) A)
      l (𝓝 (regionEntropy ν A))) :
    Tendsto (fun i => cmi (finiteEntropy (ν' i) (U' i)) s ∅ (U' i \ t)) l
      (𝓝 (regionEntropy ν s + regionEntropy ν t - regionEntropy ν (t \ s))) := by
  refine (((h s).add (h t)).sub (h (t \ s))).congr' ?_
  filter_upwards [hU.eventually (eventually_ge_atTop t)] with i hi
  exact (finiteEntropy_exterior (ν' i) hst hi).symm

theorem tendsto_finiteEntropy_exterior (hst : s ⊆ t) :
    Tendsto (fun U => cmi (finiteEntropy ν U) s ∅ (U \ t)) atTop
      (𝓝 (regionEntropy ν s + regionEntropy ν t - regionEntropy ν (t \ s))) :=
  tendsto_exterior_of_finiteEntropy ν (fun _ => ν) id tendsto_id hst (tendsto_finiteEntropy ν)

/-- A buffer with bounded exterior information gives an entropy area
bound once its number of sites is bounded by the perimeter. -/
theorem regionEntropy_le_of_exterior (hst : s ⊆ t) {C : ℝ}
    (h : regionEntropy ν s + regionEntropy ν t - regionEntropy ν (t \ s) ≤ C) :
    regionEntropy ν s ≤ C / 2 + (t \ s).card * Real.log 2 := by
  have ha := regionEntropy_abs_sub ν disjoint_sdiff_self_right
    (Finset.union_sdiff_of_subset hst)
  linarith [(abs_le.mp ha).1, regionEntropy_le ν (t \ s)]

end UniqueCFT.Entropy
end
