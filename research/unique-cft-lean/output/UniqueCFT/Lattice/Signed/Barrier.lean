module

public import UniqueCFT.Lattice.Signed.Prediction
public import UniqueCFT.Lattice.SignedPivot.Reading
import IsingI.Record.Basic

/-!
# Two intermediate annuli on the original lattice

The near reading is replaced on the outer strip of its own annulus.
The far reading is replaced on a full box. Its exact prediction is in
fact measurable on the boundary alone, so the error still lies beyond
half the far radius.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Mixing MeasureTheory Entropy
open Entropy.Transfer (Separates)
open UniqueCFT.Transfer (shell mem_shell Boundary)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

def far (m : ℕ) := (box (3*m)).filter fun i => m/2 ≤ latticeRadius i

variable {m n : ℕ} {U V W : Finset Site} (ν : CriticalState)

theorem mem_inner {i : Site} : i ∈ inner n ↔ latticeRadius i ≤ n :=
  mem_box_iff_latticeRadius_le

theorem mem_outer {i : Site} : i ∈ outer n ↔ latticeRadius i ≤ 3*n ∧ 2*n < latticeRadius i := by
  change i ∈ box (3*n) \ box (2*n) ↔ _
  simp only [Finset.mem_sdiff,mem_box_iff_latticeRadius_le,not_le]

theorem mem_far {i : Site} : i ∈ far m ↔ latticeRadius i ≤ 3*m ∧ m/2 ≤ latticeRadius i := by
  simp only [far,Finset.mem_filter,mem_box_iff_latticeRadius_le]

theorem outer_far (m : ℕ) : outer m ⊆ far m :=
  fun _ hi => mem_far.mpr ⟨(mem_outer.mp hi).1,by have := (mem_outer.mp hi).2;omega⟩

theorem outer_near (n : ℕ) : outer n ⊆ box (3*n) :=
  fun _ hi => (Finset.mem_sdiff.mp hi).1

theorem inner_near (n : ℕ) : inner n ⊆ box (3*n) :=
  fun _ hi => mem_box_iff_latticeRadius_le.mpr (by have := mem_inner.mp hi; omega)

theorem rim_far (m : ℕ) : shell 0 m ⊆ far m := by
  intro i hi
  have h := mem_shell.mp hi
  rw [sub_zero] at h
  exact mem_far.mpr (by omega)

theorem rim_inner (m : ℕ) : shell 0 m ⊆ inner m := by
  intro i hi
  have h := mem_shell.mp hi
  rw [sub_zero] at h
  exact mem_inner.mpr h.le

private theorem separates_of_rim (h : shell 0 m ⊆ W) (ha : U ⊆ inner m)
    (hb : ∀ x ∈ V, m < latticeRadius x) : Separates ν.val U W V := by
  have hh : Boundary {x | latticeRadius x ≤ m} W := by
    intro k i hi j hj
    change latticeRadius i.val ≤ m at hi
    change ¬ latticeRadius j.val ≤ m at hj
    rcases hi.eq_or_lt with he|he
    · exact Or.inl (h (mem_shell.mpr (by rwa [sub_zero])))
    exact Or.inr (Or.inr (IsingI.Harnack.cut 0 m i j
      (by rwa [sub_zero]) (by rw [sub_zero];omega)))
  exact hh.separates ν (fun _ hx => mem_inner.mp (ha hx)) (fun i hi => (hb i hi).not_ge)

theorem separates_inner (hn : 0 < n) (hnm : 3*n ≤ m) :
    Separates ν.val (inner n) (outer n) (outer m) := by
  refine separates_of_rim ν (m := 3*n) ?_ (inner_near n) ?_
  · intro i hi
    have h := mem_shell.mp hi
    rw [sub_zero] at h
    exact mem_outer.mpr (by omega)
  · intro i hi
    have := (mem_outer.mp hi).2
    omega

theorem separates_rim (m : ℕ) : Separates ν.val (inner m) (shell 0 m) (outer m) := by
  refine separates_of_rim ν (Finset.Subset.refl _) (Finset.Subset.refl _) ?_
  intro i hi
  have := (mem_outer.mp hi).2
  omega

private theorem local_test {F : SpinConfiguration → ℝ} (lf : SpinLocal U F)
    (σ : SpinConfiguration) :
    (∫ τ, F τ * patternInd (readPattern U σ) τ ∂ν.val.toMeasure) =
      F σ * ν.val.toMeasure.real (cylinder (readPattern U σ)) := by
  have he : (fun τ => F τ * patternInd (readPattern U σ) τ) =
      fun τ => F σ * patternInd (readPattern U σ) τ := by
    funext τ
    by_cases h : τ ∈ cylinder (readPattern U σ)
    · rw [lf τ σ (fun i hi => congrFun h ⟨i,hi⟩)]
    · simp [patternInd,h]
  rw [he,integral_const_mul,patternInd_mean]

/-- Conditioning on all sites inside the outer annulus gives precisely
the same predictor as conditioning on its inner boundary. -/
theorem predict_rim {H : SpinConfiguration → ℝ} (lh : SpinLocal (outer m) H) :
    recordPrediction ν.val (outer m) (inner m) H =
      recordPrediction ν.val (outer m) (shell 0 m) H := by
  funext σ
  let G := patternInd (readPattern (inner m) σ)
  have lg : SpinLocal (inner m) G := patternInd_local _
  have hsep : Separates ν.val (outer m) (shell 0 m) (inner m) := by
    intro b w a
    rw [Entropy.Transfer.pair_comm ν.val b w,Entropy.Transfer.pair_comm ν.val w a,
      mul_comm (Entropy.Transfer.pair ν.val (shell 0 m) (outer m) w b),
      ← separates_rim ν m a w b]
    unfold Entropy.Transfer.triple
    rw [Set.inter_comm (cylinder b)]
  apply mul_right_cancel₀ (Report.pattern_positive ν (readPattern (inner m) σ)).ne'
  rw [← local_test ν (recordPrediction_local ν.val _ _ H) σ,
    ← local_test ν ((recordPrediction_local ν.val _ _ H).mono (rim_inner m)) σ,
    recordPrediction_pair ν.val lh lg,recordPrediction_separated ν hsep lh lg]

theorem predict_far_local {H : SpinConfiguration → ℝ} (lh : SpinLocal (outer m) H) :
    SpinLocal (far m) (recordPrediction ν.val (outer m) (inner m) H) := by
  rw [predict_rim ν lh]
  exact (recordPrediction_local ν.val _ _ H).mono (rim_far m)

/-- Both replacements preserve the cross covariance exactly. -/
theorem predict_pair (hn : 0 < n) (hnm : 3*n ≤ m) {F H : SpinConfiguration → ℝ}
    (lf : SpinLocal (inner n) F) (lh : SpinLocal (outer m) H) :
    spinCov ν (recordPrediction ν.val (inner n) (outer n) F)
      (recordPrediction ν.val (outer m) (inner m) H) = spinCov ν F H := by
  have hlu : outer n ⊆ inner m := fun _ hi => mem_inner.mpr ((mem_outer.mp hi).1.trans hnm)
  rw [predict_rim ν lh,
    spinCov_predict_right ν (separates_rim ν m)
      ((recordPrediction_local _ _ _ _).mono hlu) lh,
    spinCov_predict_left ν (separates_inner ν hn hnm) lf lh]

end UniqueCFT.SignedPivot
end
