module

public import StressTensor.Detect.Fold
public import StressTensor.Detect.Power
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Linarith

/-! The two reflections fix the third coordinate. Use that coordinate
as Euclidean time in the ordered partition, with a shift chosen only
after the compact support of the detecting test is known. -/

@[expose] public section
noncomputable section
namespace StressTensor.Detect

open MeasureTheory Metric QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Coupling UniqueCFT.OrderedTest
open StressTensor.KernelScale StressTensor.Separation

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {U : Set (Point 2)} {n : ℕ}

private def frame (L : ℝ) : Rigid where
  Q := (Equiv.swap 0 2).permMatrix ℝ
  orthogonal := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one]
  shift := Pi.single 0 L

private theorem at_zero (L : ℝ) (x : Point 2) : (frame L).motion x 0 = x 2 + L := by
  simp [Rigid.motion_apply, frame, Matrix.permMatrix_mulVec]

private theorem at_one (L : ℝ) (x : Point 2) : (frame L).motion x 1 = x 1 := by
  norm_num [Rigid.motion_apply, frame, Matrix.permMatrix_mulVec, Equiv.swap_apply_def]

private theorem at_two (L : ℝ) (x : Point 2) : (frame L).motion x 2 = x 0 := by
  norm_num [Rigid.motion_apply, frame, Matrix.permMatrix_mulVec]

private def clean (U : Set (Point 2)) := U ∩ {x | x 0 ≠ 0} ∩ {x | x 1 ≠ 0}

private def region (L : ℝ) (U : Set (Point 2)) :=
  {x : Point 2 | 0 < x 0} ∩ (frame L).motion.symm ⁻¹' clean U

private theorem open_region (hU : IsOpen U) (L : ℝ) : IsOpen (region L U) := by
  have ho : IsOpen (clean U) := (hU.inter (isOpen_ne_fun (continuous_apply 0)
    continuous_const)).inter (isOpen_ne_fun (continuous_apply 1) continuous_const)
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    (ho.preimage (frame L).motion.symm.continuous)

private theorem from_region (L : ℝ) {x : Point 2} (hx : x ∈ region L U) :
    x 2 ≠ 0 ∧ x 1 ≠ 0 := by
  have ha : (frame L).motion.symm x 0 ≠ 0 := hx.2.1.2
  have hb : (frame L).motion.symm x 1 ≠ 0 := hx.2.2
  rw [← at_two L ((frame L).motion.symm x), Homeomorph.apply_symm_apply] at ha
  rw [← at_one L ((frame L).motion.symm x), Homeomorph.apply_symm_apply] at hb
  exact ⟨ha, hb⟩

private theorem ball_sign {c : Point 2} {δ : ℝ} (hδ : 0 < δ) (i : Fin 3)
    (h : ∀ x ∈ closedBall c δ, x i ≠ 0) :
    (∀ x ∈ closedBall c δ, 0 < x i) ∨ (∀ x ∈ closedBall c δ, x i < 0) := by
  have hc : δ < |c i| := by
    by_contra! hl
    have hm : Function.update c i 0 ∈ closedBall c δ := by
      rw [mem_closedBall, dist_pi_le_iff hδ.le]
      intro k
      by_cases hk : k = i
      · subst k
        simpa using hl
      · simpa [Function.update_of_ne hk] using hδ.le
    exact h _ hm (Function.update_self ..)
  have hb (x) (hx : x ∈ closedBall c δ) : -δ ≤ x i - c i ∧ x i - c i ≤ δ := by
    have hi := (dist_pi_le_iff hδ.le).mp (mem_closedBall.mp hx) i
    rwa [Real.dist_eq, abs_le] at hi
  rcases le_or_gt 0 (c i) with hp|hp
  · rw [abs_of_nonneg hp] at hc
    left
    intro x hx
    linarith [(hb x hx).1]
  · rw [abs_of_neg hp] at hc
    right
    intro x hx
    linarith [(hb x hx).2]

private theorem pull_support (L : ℝ) {f : RealTest} {x : Point 2}
    (hx : x ∈ tsupport ⇑((frame L).pull f)) : (frame L).motion x ∈ tsupport ⇑f := by
  rwa [show ⇑((frame L).pull f) = ⇑f ∘ (frame L).motion from funext ((frame L).pull_apply f),
    tsupport_comp_eq_preimage, Set.mem_preimage] at hx

private theorem pull_piece (L : ℝ) {f : RealTest} (hf : Window (region L U) f) :
    Piece U ((frame L).pull f) := by
  obtain ⟨c,δ,hδ,hsub,hv⟩ := hf.ball
  have hb (x) (hx : x ∈ tsupport ⇑((frame L).pull f)) :
      (frame L).motion x ∈ closedBall c δ := hsub (pull_support L hx)
  refine ⟨(frame L).pull_compact hf.compact, ?_, ?_, ?_⟩
  · intro x
    rw [Rigid.pull_apply]
    exact hf.nonneg _
  · intro x hx
    have h : (frame L).motion.symm ((frame L).motion x) ∈ U := (hv (hb x hx)).2.1.1
    rwa [Homeomorph.symm_apply_apply] at h
  · have h0 := ball_sign hδ 2 (fun x hx => (from_region L (hv hx)).1)
    have h1 := ball_sign hδ 1 (fun x hx => (from_region L (hv hx)).2)
    rcases h0 with h0|h0 <;> rcases h1 with h1|h1
    · refine ⟨0, fun x hx => ?_⟩
      simpa [Chamber, at_one, at_two] using And.intro (h0 _ (hb x hx)) (h1 _ (hb x hx))
    · refine ⟨2, fun x hx => ?_⟩
      simpa [Chamber, act, at_one, at_two] using And.intro (h0 _ (hb x hx)) (h1 _ (hb x hx))
    · refine ⟨1, fun x hx => ?_⟩
      simpa [Chamber, act, at_one, at_two] using And.intro (h0 _ (hb x hx)) (h1 _ (hb x hx))
    · refine ⟨3, fun x hx => ?_⟩
      simpa [Chamber, act, at_one, at_two] using And.intro (h0 _ (hb x hx)) (h1 _ (hb x hx))

private theorem pull_separate (L : ℝ) {f : Fin n → RealTest} (hs : Sortable f) :
    Separate (fun i => (frame L).pull (f i)) := by
  obtain ⟨e,he⟩ := hs
  intro i j hij x hx y hy hxy
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  have hi := pull_support L hx
  have hj := pull_support L hy
  have heq : (frame L).motion x 0 = (frame L).motion y 0 := by rw [at_zero, at_zero, hxy]
  rcases lt_or_gt_of_ne (fun h => hij (congrArg e h) : i ≠ j) with h|h
  · exact (he i j h _ hi _ hj).ne heq
  · exact (he j i h _ hj _ hi).ne heq.symm

/-- Locality of the vector suffices. No dilation eigenvalue or
reflection eigenvalue is needed. -/
theorem of_local (hμ : IsSubsequentialScalingLimit ν p a μ)
    (ho : IsOpen U) (hu : ∀ g x, act g x ∈ U → x ∈ U)
    {y : Lp ℝ 2 μ.toMeasure} (hy : y ∈ space μ U) (hn : y ≠ 0) :
    Detected y U := by
  have hm : y ∈ space μ (clean U) :=
    erase_coordinate hμ _ 1 0 (erase_coordinate hμ U 0 0 hy)
  obtain ⟨g,n,hg,hv,he⟩ := exists_power hμ hm hn
  obtain ⟨b,hb⟩ := (hg.isCompact.image (continuous_apply (2 : Fin 3))).bddBelow
  let L := 1 - b
  have hs : tsupport ⇑((frame L).push g) ⊆ region L U := by
    rw [show ⇑((frame L).push g) = ⇑g ∘ (frame L).motion.symm from
      funext ((frame L).push_apply g), tsupport_comp_eq_preimage]
    intro x hx
    refine ⟨?_, hv hx⟩
    have hl : b ≤ (frame L).motion.symm x 2 := hb ⟨_, hx, rfl⟩
    have hz := at_zero L ((frame L).motion.symm x)
    rw [Homeomorph.apply_symm_apply] at hz
    change 0 < x 0
    rw [hz]
    unfold L
    linarith
  obtain ⟨f, hsort, hw, hne⟩ :=
    exists_sortable_pull hμ (frame L) hg hs (open_region ho L) (fun _ h => h.1) he
  exact of_pieces hμ hu (fun i => pull_piece L (hw i)) (pull_separate L hsort) hne

end StressTensor.Detect
end
