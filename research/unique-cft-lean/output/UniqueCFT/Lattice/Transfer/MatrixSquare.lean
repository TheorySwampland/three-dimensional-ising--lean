module

public import UniqueCFT.Lattice.Transfer.CriticalProxy
public import UniqueCFT.Lattice.Strip.Window.Update
import UniqueCFT.Lattice.Strip.Window.OddsPlane
import Mathlib.Tactic.Positivity

/-!
# A bounded plane input through a variable diagonal

The exterior determines a column-dependent diagonal multiplier. This
does not enlarge the cost of dropping the distant record.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open Filter MeasureTheory Entropy Entropy.Transfer Mixing Record
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ} {U E M : Finset PlaneSite} {a s D : ℝ}
    (B : Matrix (Pattern U) (Pattern U) ℝ) {f g : Pattern U → Pattern E → ℝ}

def rightMatrix (g : Pattern U → Pattern E → ℝ) (e : Pattern E) :=
  B * Matrix.diagonal (fun i => g i e)

theorem rightMatrix_norm (hg : ∀ i e, |g i e| ≤ 1) (e : Pattern E) :
    ‖rightMatrix B g e‖ ≤ ‖B‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
    (StripWindow.Update.diagonal_norm_le fun i => hg i e))

def planeTest (f : Pattern U → Pattern E → ℝ) (σ : SpinConfiguration) :=
  f (readPattern U (planeRead σ)) (readPattern E (planeRead σ))

def planeAction (ρ : ProbabilityMeasure (PlaneSite → Bool)) (M : Finset PlaneSite)
    (B : Matrix (Pattern U) (Pattern U) ℝ) (g : Pattern U → Pattern E → ℝ)
    (σ : SpinConfiguration) :=
  spinAction ρ M (rightMatrix B g (readPattern E (planeRead σ))) σ

theorem plane_read_extend (σ : BoxConfig n) :
    planeRead (extendSpin (box n) σ) = planeBoxRead σ := by
  funext i
  by_cases h : planeEmbed i ∈ box n
  · have h' : planeEmbed i ∈ QFTModel.Ising3D.box n := h
    simp only [planeRead, Function.comp_apply, extendSpin, planeBoxRead, dite_eq_left h,
      dite_eq_left h']
    rfl
  have h' : planeEmbed i ∉ QFTModel.Ising3D.box n := h
  simp only [planeRead, Function.comp_apply, extendSpin, planeBoxRead, dite_eq_right h,
    dite_eq_right h']

theorem planeTest_extend (f : Pattern U → Pattern E → ℝ) (σ : BoxConfig n) :
    planeTest f (extendSpin (box n) σ) = f (readPlane n U σ) (readPlane n E σ) := by
  rw [planeTest, plane_read_extend, readPlane, readPlane]

theorem planeAction_extend (M : Finset PlaneSite) (g : Pattern U → Pattern E → ℝ)
    (σ : BoxConfig n) :
    planeAction (planeBoxLaw n) M B g (extendSpin (box n) σ) =
      insertAt (planeBoxLaw n) M (rightMatrix B g (readPlane n E σ)) (planeBoxRead σ) := by
  rw [planeAction, action_extend, plane_read_extend, readPlane]

theorem planeAction_square (q : Narrow.Power) (ha : 0 < a) (has : a ≤ s) (hD : 0 < D)
    (hsmall : 3 * (q.b : ℝ) * s ≤ D)
    (hu : U ⊆ planeBox n) (he : E ⊆ planeBox n \ U)
    (hs : ∀ i ∈ U, ∀ j ∈ U, a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ) ≤ 3 * s)
    (ht : ∀ i ∈ U, ∀ j ∈ (planeBox n \ U) \ E,
      D ≤ a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ))
    (hg : ∀ i e, |g i e| ≤ 1) :
    freeAverage n (fun σ =>
      (planeAction (planeBoxLaw n) (planeBox n \ U) B g σ -
        planeAction (planeBoxLaw n) E B g σ) ^ 2) ≤
      (2 * (q.C * (3 * s / D) ^ q.α) * ‖B‖) ^ 2 := by
  let M := planeBox n \ U
  let F := M \ E
  let A (m : Pattern M) := rightMatrix B g (restrictPattern he m)
  have hf : F ⊆ planeBox n := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hC := q.hC
  have hs' := ha.trans_le has
  have hδ : 0 ≤ q.C * (3 * s / D) ^ q.α := by positivity
  have ho (z : Pattern E) : CrossRatioBound (pinnedTable (planeBoxLaw n) U F z)
      (1 + q.C * (3 * s / D) ^ q.α) := by
    apply StripWindow.Likelihood.odds_planeBox hu (he.trans Finset.sdiff_subset) hf z
    apply q.physical ha has hD hsmall
    · intro i hi j hj
      obtain ⟨u, hu'⟩ := (mem_planeBlock_iff hu i).mp hi
      obtain ⟨v, hv'⟩ := (mem_planeBlock_iff hu j).mp hj
      rw [← hu', ← hv']
      exact hs _ u.prop _ v.prop
    intro i hi j hj
    obtain ⟨u, hu'⟩ := (mem_planeBlock_iff hu i).mp hi
    obtain ⟨v, hv'⟩ := (mem_planeBlock_iff hf j).mp hj
    rw [← hu', ← hv']
    exact ht _ u.prop _ v.prop
  let φ (m : Pattern M) (u : Pattern U) :=
    (vacuumAction (A m) (fun i => pair (planeBoxLaw n) U M i m) u -
      vacuumAction (A m) (fun i => pair (planeBoxLaw n) U E i (restrictPattern he m)) u) ^ 2
  simp only [freeAverage, planeAction_extend]
  exact (free_average_record (n := n) φ).trans_le
    (insertion_family Finset.disjoint_sdiff (Finset.union_sdiff_of_subset he) A
      (fun m => rightMatrix_norm B hg _) (pair_positive hu Finset.sdiff_subset Finset.disjoint_sdiff)
      (pair_positive hu (he.trans Finset.sdiff_subset) (Finset.disjoint_sdiff.mono_right he)) hδ ho)

theorem planeAction_gap (q : Narrow.Power) (ha : 0 < a) (has : a ≤ s) (hD : 0 < D)
    (hsmall : 3 * (q.b : ℝ) * s ≤ D)
    (hu : U ⊆ planeBox n) (he : E ⊆ planeBox n \ U)
    (hs : ∀ i ∈ U, ∀ j ∈ U, a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ) ≤ 3 * s)
    (ht : ∀ i ∈ U, ∀ j ∈ (planeBox n \ U) \ E,
      D ≤ a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ))
    (hf : ∀ i e, |f i e| ≤ 1) (hg : ∀ i e, |g i e| ≤ 1) :
    |freeAverage n (fun σ => planeTest f σ * planeAction (planeBoxLaw n) (planeBox n \ U) B g σ) -
      freeAverage n (fun σ => planeTest f σ * planeAction (planeBoxLaw n) E B g σ)| ≤
      2 * (q.C * (3 * s / D) ^ q.α) * ‖B‖ := by
  have h := planeAction_square B q ha has hD hsmall hu he hs ht hg
  rw [freeAverage, freeAverage, ← DSS.average_sub]
  simp only [mul_comm (planeTest f _), ← sub_mul]
  have hC := q.hC
  have hs' := ha.trans_le has
  exact average_pair_le (boxJ n) 0 (fun σ =>
    planeAction (planeBoxLaw n) (planeBox n \ U) B g (extendSpin (box n) σ) -
    planeAction (planeBoxLaw n) E B g (extendSpin (box n) σ))
    (fun σ => planeTest f (extendSpin (box n) σ))
    (fun _ => hf _ _) (by positivity) h

end UniqueCFT.Transfer
end
