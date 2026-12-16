module

public import UniqueCFT.Entropy.MatrixWord
public import UniqueCFT.Lattice.PlaneInnerAction

/-!
# Interior matrix words preserving measured registers

The class of recoverable real operators is closed under composition,
adjoints and real linear combinations. Every approximant in this class
is an actual matrix on the two original alphabets.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Realization

open Entropy Kosaki Kosaki.Fiber Mutual MeasureTheory QFTModel.Ising3D ContinuousLinearMap
open scoped Matrix

set_option synthInstance.maxSize 1024

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : CriticalState} {P : ℕ → Pair}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {M : Realization P ν μ E}
    {X Y : ∀ n, Matrix (Windows P n) (Windows P n) ℝ} {x y : E →L[ℝ] E}

namespace InnerAction

theorem comp (hx : M.InnerAction X x) (hy : M.InnerAction Y y) :
    M.InnerAction (fun n => X n * Y n) (x.comp y) := by
  constructor
  · simp only [act_mul]
    exact hx.strong.comp hy.strong
  · simp only [act_mul, adjoint_comp]
    exact hy.strongAdjoint.comp hx.strongAdjoint

theorem transpose (hx : M.InnerAction X x) :
    M.InnerAction (fun n => (X n)ᵀ) (adjoint x) := by
  constructor
  · simp only [act_transpose]
    exact hx.strongAdjoint
  · simp only [act_transpose, adjoint_adjoint]
    exact hx.strong

theorem add (hx : M.InnerAction X x) (hy : M.InnerAction Y y) :
    M.InnerAction (fun n => X n + Y n) (x + y) := by
  constructor
  · simp only [act_add]
    exact hx.strong.add hy.strong
  · simp only [act_add, map_add]
    exact hx.strongAdjoint.add hy.strongAdjoint

theorem smul (hx : M.InnerAction X x) (c : ℝ) :
    M.InnerAction (fun n => c • X n) (c • x) := by
  constructor
  · simp only [act_smul]
    exact hx.strong.smul c
  · simp only [act_smul, map_smulₛₗ, starRingEnd_apply, star_trivial]
    exact hx.strongAdjoint.smul c

theorem square (hx : M.InnerAction X x) {d : ℝ}
    (he : DensityRecovery M.model (StrongApproximation M.compare) ((adjoint x).comp x) d) :
    StrongSquare M.model (StrongApproximation M.compare) X x d :=
  ⟨hx.strong, hx.strongAdjoint, he⟩

end InnerAction

variable {S L : ℕ → Type*} [∀ n, DecidableEq (L n)]
    {k : ∀ n, Windows P n ≃ S n × L n}

/-- The measured register is part of the trial alphabet and stays unchanged. -/
def InnerWord (M : Realization P ν μ E) (k : ∀ n, Windows P n ≃ S n × L n)
    (x : E →L[ℝ] E) : Prop :=
  ∃ X : ∀ n, Matrix (Windows P n) (Windows P n) ℝ,
    (∀ n, readOn (k n) (X n) = X n) ∧ M.InnerAction X x

namespace InnerWord

theorem comp (hx : M.InnerWord k x) (hy : M.InnerWord k y) : M.InnerWord k (x.comp y) := by
  obtain ⟨X,hX,hx⟩ := hx
  obtain ⟨Y,hY,hy⟩ := hy
  refine ⟨_,fun n => ?_,hx.comp hy⟩
  have he := readOn_mul_left (k n) (X n) (Y n)
  rwa [hX, hY] at he

theorem adj (hx : M.InnerWord k x) : M.InnerWord k (adjoint x) := by
  obtain ⟨X,hX,hx⟩ := hx
  exact ⟨_,fun n => by rw [readOn_transpose, hX],hx.transpose⟩

theorem add (hx : M.InnerWord k x) (hy : M.InnerWord k y) : M.InnerWord k (x + y) := by
  obtain ⟨X,hX,hx⟩ := hx
  obtain ⟨Y,hY,hy⟩ := hy
  exact ⟨_,fun n => by rw [readOn_add, hX, hY],hx.add hy⟩

theorem smul (hx : M.InnerWord k x) (c : ℝ) : M.InnerWord k (c • x) := by
  obtain ⟨X,hX,hx⟩ := hx
  exact ⟨_,fun n => by rw [readOn_smul, hX],hx.smul c⟩

end InnerWord
end UniqueCFT.StripWindow.Realization
end
