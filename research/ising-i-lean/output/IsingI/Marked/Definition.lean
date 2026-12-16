module

public import IsingI.BoxHit.Definition
public import NonGaussianQFT.Grid.CompareBox
public import NonGaussianQFT.Fold.Disclosure

/-! Finite-volume inputs for the comparison with a deterministic set of
marks. The surviving positive domain H may have holes, and its reflected
copy is deleted in exactly the same way. -/

@[expose] public section
noncomputable section
namespace IsingI.BoxHit

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Grid RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Probability that the folded attachment in H hits W. -/
def foldHit (M : FoldedGraph V E) (H W : Finset V) : ℝ :=
  M.half.fold M.plane (H ∪ M.plane) 0 0
    (fun n m => if ¬ Disjoint (M.half.reached (occupied n ∪ occupied m) M.plane) W
      then 1 else 0) / M.full.Z (M.both H H) 0

/-- Probability that the component of w in two ordinary vacua meets B. -/
def ordinaryHit (g : Graph V E) (D : Finset V) (w : V) (B : Finset V) : ℝ :=
  g.two D 0 0 (fun n m => if ¬ Disjoint (g.root w n m) B then 1 else 0) / g.Z D 0 ^ 2

/-- The box of a given radius as a set of vertices in the ambient graph. -/
def window (n : ℕ) (x : Site) (r : ℕ) : Finset ↥(box n) :=
  inside (box n) (translate x (box r))

/-- Intact buffer. The reflected two-point function uses the very same
surviving graph as the folded hit. -/
def GoodFold (ν : CriticalState) (r b L : ℕ) (C : ℝ) : Prop :=
  ∀ (s : ℕ), 0 < s → L * r ≤ s → ∀ (i : Fin 3) (x : Site), (s : ℤ) ≤ 4 * x i →
    ∀ (n : ℕ) (hx : x ∈ box n), translate x (box (b * r)) ⊆ box n →
      ∀ H ⊆ (foldedBox n i).side, window n x (b * r) ⊆ H →
        foldHit (foldedBox n i) H (window n x r) ≤ C / density ν r *
          (graph (box n)).corrIn ((foldedBox n i).both H H) ⟨x, hx⟩
            ((foldedBox n i).flip ⟨x, hx⟩)

/-- Arbitrary surviving domain. The hit cost is paid even on a bad record. -/
def RoughFold (ν : CriticalState) (r L : ℕ) (C : ℝ) : Prop :=
  ∀ (s : ℕ), 0 < s → L * r ≤ s → ∀ (i : Fin 3) (x : Site), (s : ℤ) ≤ 4 * x i →
    ∀ (n : ℕ), x ∈ box n → translate x (box r) ⊆ box n →
      ∀ H ⊆ (foldedBox n i).side,
        foldHit (foldedBox n i) H (window n x r) ≤ C * (density ν s / density ν r)

/-- One positive-side vacuum component hitting the enlarged buffer. -/
def BufferHit (ν : CriticalState) (r b L : ℕ) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (i : Fin 3) (x : Site), x ∈ box n → translate x (box (b * r)) ⊆ box n →
    window n x (b * r) ⊆ (foldedBox n i).side →
    ∀ w : ↥(box n), w ∈ (foldedBox n i).side → L * r ≤ latticeRadius (w.val - x) →
      ordinaryHit (graph (box n)) (foldedBox n i).side w (window n x (b * r)) ≤
        C * (spinCorrelation ν (w.val - x) ^ 2 / density ν r)

end IsingI.BoxHit
end
