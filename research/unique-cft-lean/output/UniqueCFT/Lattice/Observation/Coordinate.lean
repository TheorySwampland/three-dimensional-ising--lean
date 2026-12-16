module

public import UniqueCFT.Lattice.Observation.Cut

/-!
A coordinate realization of mismatched observations. Within each model
a noise coordinate belongs to at most one cell. The two cell partitions
can be different. Cutting by whole model cells then splits each input
cell into disjoint exterior and interior pieces.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open MeasureTheory Gaussian Overlap Mixture
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped RealInnerProductSpace Classical

variable {τ : Type} [Fintype τ] {D I : Finset Site}
    {v : ↥D → EuclideanSpace ℝ τ} {a : ↥I → EuclideanSpace ℝ τ}
    {S P : Finset ↥D} {U : Finset ↥I} {s t : ℝ}

/-- Every noise coordinate belongs to at most one site of this array. -/
def SeparateCells (v : ↥D → EuclideanSpace ℝ τ) : Prop :=
  ∀ i j, i ≠ j → ∀ k, v i k = 0 ∨ v j k = 0

theorem SeparateCells.orthogonal (h : SeparateCells v) : Signal.Orthogonal v := by
  intro i j hij
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases h i j hij k with hi | hj
  · exact (congrArg (fun x => ⟪x, v j k⟫) hi).trans (inner_zero_left _)
  · exact (congrArg (fun x => ⟪v i k, x⟫) hj).trans (inner_zero_right _)

/-- Coordinates used by the selected model cells. -/
def insideCoord (v : ↥D → EuclideanSpace ℝ τ) (S : Finset ↥D) (k : τ) : Prop :=
  ∃ i ∈ S, v i k ≠ 0

/-- Reorder a finite orthogonal array into exterior and interior parts. -/
def coordinateSplit (P : τ → Prop) :
    EuclideanSpace ℝ τ ≃ₗᵢ[ℝ] WithLp 2
      (EuclideanSpace ℝ {k // ¬P k} × EuclideanSpace ℝ {k // ¬¬P k}) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.sumCompl (fun k => ¬P k)).symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℝ))

theorem coordinateSplit_fst (P : τ → Prop) (y : EuclideanSpace ℝ τ)
    (k : {k // ¬P k}) : (Gaussian.split (coordinateSplit P) y).1 k = y k.val := rfl

theorem coordinateSplit_snd (P : τ → Prop) (y : EuclideanSpace ℝ τ)
    (k : {k // ¬¬P k}) : (Gaussian.split (coordinateSplit P) y).2 k = y k.val := rfl

theorem SeparateCells.interior (h : SeparateCells v) (P : τ → Prop) :
    SeparateCells (interiorSignal (coordinateSplit P) v) :=
  fun i j hij k => h i j hij k.val

theorem SeparateCells.cut (h : SeparateCells v) (S : Finset ↥D) :
    WholeCut (coordinateSplit (insideCoord v S)) v S := by
  constructor
  · intro i hi
    ext k
    exact by_contra fun hne => k.property ⟨i, hi, hne⟩
  · intro i hi
    ext k
    obtain ⟨j, hj, hj'⟩ := not_not.mp k.property
    exact (h i j (fun hij => hi (hij.symm ▸ hj)) k.val).resolve_right hj'

/-- Cells from the two grids sharing some nonzero noise coordinate. -/
def touches (v : ↥D → EuclideanSpace ℝ τ) (a : ↥I → EuclideanSpace ℝ τ)
    (i : ↥D) (j : ↥I) : Prop := ∃ k, v i k ≠ 0 ∧ a j k ≠ 0

/-- All input cells sampled by the coordinate cut. -/
def activeInputs (v : ↥D → EuclideanSpace ℝ τ) (a : ↥I → EuclideanSpace ℝ τ)
    (S : Finset ↥D) : Finset ↥I :=
  Finset.univ.filter fun j => ∃ i ∈ S, touches v a i j

theorem interiorSignal_zero_of_inactive (j : ↥I) (hj : j ∉ activeInputs v a S) :
    interiorSignal (coordinateSplit (insideCoord v S)) a j = 0 := by
  ext k
  obtain ⟨i, hi, hi'⟩ := not_not.mp k.property
  exact by_contra fun hne => hj (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, i, hi, k.val, hi', hne⟩)

/-- A geometrical visibility condition on the two coordinate arrays. -/
def CellRange (v : ↥D → EuclideanSpace ℝ τ) (a : ↥I → EuclideanSpace ℝ τ)
    (s t : ℝ) : Prop :=
  ∀ i j, (latticeRadius (j.val - i.val) : ℝ) ≤ s →
    ∀ k l, touches v a i k → touches v a j l → (latticeRadius (l.val - k.val) : ℝ) ≤ t

theorem touches_of_inner {i : ↥D} {j : ↥I} (h : ⟪v i, a j⟫ ≠ 0) :
    touches v a i j := by
  by_contra hn
  apply h
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hi : v i k = 0
  · exact (congrArg (fun x => ⟪x, a j k⟫) hi).trans (inner_zero_left _)
  · have hj : a j k = 0 := by_contra fun hz => hn ⟨k, hi, hz⟩
    exact (congrArg (fun x => ⟪v i k, x⟫) hj).trans (inner_zero_right _)

theorem CellRange.interactions {r : ℝ} (h : CellRange v a r t) (hs : 2 * s ≤ r) :
    InteractionRange v a s t :=
  fun i j hdist k l hik hjl => h i j (hdist.trans hs) k l
    (touches_of_inner hik) (touches_of_inner hjl)

omit [Fintype τ] in
theorem CellRange.active_diameter (h : CellRange v a s t)
    (hdiam : ∀ i j : ↥S, (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ s)
    (k l : ↥(activeInputs v a S)) :
    (latticeRadius (l.val.val - k.val.val) : ℝ) ≤ t := by
  obtain ⟨i, hi, hi'⟩ := (Finset.mem_filter.mp k.property).2
  obtain ⟨j, hj, hj'⟩ := (Finset.mem_filter.mp l.property).2
  exact h i j (hdiam ⟨i, hi⟩ ⟨j, hj⟩) k.val l.val hi' hj'

variable {ν : CriticalState} {ℓ d p : ℝ} {m : ↥D} {n : ℕ}

/-- A local report from two separately disjoint arrays on a common noise
space. No explicit decomposition or likelihood hypotheses are required. -/
theorem LocalReport.of_coordinates
    (hp : 1 ≤ 2 * p) (hs : 1 ≤ s) (ht : 1 ≤ t) (hℓ : 2 ≤ ℓ)
    (hv : SeparateCells v) (ha : SeparateCells a)
    (hvis : CellRange v a (ℓ * s) (ℓ * t))
    (hdiam : ∀ i j : ↥S, (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ ℓ * s)
    (hm : ∀ i, 2 * p * ‖v i‖ ^ 2 ≤ d / varianceScale ν s)
    (hi : ∀ k, ‖a k‖ ^ 2 ≤ d / varianceScale ν t)
    (hsep : ∀ i ∈ S, ∀ j ∈ P, ⌊s⌋₊ < latticeRadius (j.val - i.val))
    (hz : ∀ i : ↥D, latticeRadius (i.val - m.val) ≤ n → i ∈ S) :
    LocalReport ν D (arrayFieldLaw v a) P m n ℓ d p :=
  LocalReport.of_cut (hv.cut S) hp hs ht hv.orthogonal ha.orthogonal
    (ha.interior _).orthogonal interiorSignal_zero_of_inactive
    (hvis.interactions (mul_le_mul_of_nonneg_right hℓ (zero_le_one.trans hs)))
    hdiam (hvis.active_diameter hdiam) hm hi hsep hz

end UniqueCFT.Observation.Gibbs
end
