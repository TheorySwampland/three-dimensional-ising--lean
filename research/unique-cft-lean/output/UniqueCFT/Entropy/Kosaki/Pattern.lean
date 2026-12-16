module

public import UniqueCFT.Entropy.Kosaki.ChartLimit
public import UniqueCFT.Entropy.Mutual.Plane
public import UniqueCFT.Entropy.Transfer.Pattern

/-! Two-copy realization of the actual finite square-root spin state.
All reindexings come from disjoint unions of site patterns. The draw
on the two copies is the same draw used for the endpoint density. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open MeasureTheory Mutual Transfer

variable {ι : Type*} [DecidableEq ι] {s t U : Finset ι}
    {B C R : Type*} [Fintype B] [Fintype R] [Fintype C]

/-- The observed boundary can be the union of two disjoint buffer
records. The remaining pattern is the auxiliary record. -/
def exteriorPattern {a b W : Finset ι} (hd : Disjoint a b) (hw : a ∪ b ⊆ W) :
    Pattern W ≃ (Pattern a × Pattern b) × Pattern (W \ (a ∪ b)) :=
  (split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hw)).trans
    (Equiv.prodCongr (split hd rfl) (Equiv.refl _))

/-- Split a full pattern into the exterior record and the two interior regions. -/
def recordPattern (hd : Disjoint s t) (hu : s ∪ t ⊆ U)
    (e : Pattern (U \ (s ∪ t)) ≃ B × R) :
    Pattern U ≃ (B × R) × Pattern s × Pattern t :=
  ((split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hu)).trans
    (Equiv.prodComm _ _)).trans (Equiv.prodCongr e (split hd rfl))

variable (ν : ProbabilityMeasure (ι → Bool))

/-- Joint amplitude of all local and exterior spin labels. -/
def patternAmplitude (hd : Disjoint s t) (hu : s ∪ t ⊆ U)
    (e : Pattern (U \ (s ∪ t)) ≃ B × R) (w : B × R) (x : Pattern s × Pattern t) :=
  Real.sqrt (ν.toMeasure.real (cylinder ((recordPattern hd hu e).symm (w, x))))

omit [Fintype C] in
theorem finiteJoint_eq_density (hd : Disjoint s t) (hu : s ∪ t ⊆ U)
    (e : Pattern (U \ (s ∪ t)) ≃ B × R) :
    finiteJoint ν U hd = Fiber.density (patternAmplitude ν hd hu e) := by
  ext x y
  rw [finiteJoint, Matrix.reindex_apply, Matrix.submatrix_apply, reduction_apply,
    Fiber.density_apply, ← e.sum_comp (fun w =>
      patternAmplitude ν hd hu e w x * patternAmplitude ν hd hu e w y)]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [patternAmplitude, recordPattern, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map, Equiv.symm_apply_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Prod.swap_prod_mk, cylinder_split_symm]

/-- Input for the change of reference measure. The record density itself
is determined by the original spin law. -/
structure PatternWeights (B C R Y : Type*) [Fintype C] where
  p : B × R → ℝ
  hp : ∀ w, 0 < p w
  g : B → Y → ℝ
  hg : ∀ b y, 0 < g b y
  c : B → C → ℝ
  unit : ∀ b, ∑ j, c b j ^ 2 = 1

namespace PatternWeights

variable (hd : Disjoint s t) (hu : s ∪ t ⊆ U)
    (e : Pattern (U \ (s ∪ t)) ≃ B × R)
    (f : (B × C) ≃ (Pattern t × B × R) × (Pattern s × B × R))
    (W : PatternWeights B C R (Pattern s × Pattern t))

def ratio (w : B × R) (x : Pattern s × Pattern t) :=
  patternAmplitude ν hd hu e w x / (Real.sqrt (W.p w) * W.g w.1 x)

omit [Fintype B] [Fintype R] in
theorem amplitude_eq :
    Fiber.amplitude W.p W.g (W.ratio ν hd hu e) = patternAmplitude ν hd hu e := by
  funext w x
  rw [Fiber.amplitude, ratio, ← mul_assoc,
    mul_div_cancel₀ _ (mul_pos (Real.sqrt_pos.mpr (W.hp w)) (W.hg w.1 x)).ne']

/-- The exact finite joint state, without changing the spin law. -/
def model : TwoCopy (finiteJoint ν U hd) B C R where
  p := W.p
  nonneg w := (W.hp w).le
  g := W.g
  c := W.c
  unit := W.unit
  D := W.ratio ν hd hu e
  copies := f
  density := by rw [W.amplitude_eq, finiteJoint_eq_density ν hd hu e]

/-- The vacuum chart uses two draws of the entire pattern. Its
nonvanishing condition is the ordinary finite-energy condition. -/
def chart (hpos : ∀ x : Pattern U, 0 < ν.toMeasure.real (cylinder x)) :
    VacuumChart (pair ν U U) (W.model ν hd hu e f).vacuum where
  e := (W.model ν hd hu e f).reindex.trans
    (Equiv.prodCongr (recordPattern hd hu e).symm (recordPattern hd hu e).symm)
  nonzero w x := by
    have hn (z : B × R) (a : Pattern s × Pattern t) :
        Fiber.amplitude W.p W.g (W.ratio ν hd hu e) z a ≠ 0 := by
      rw [W.amplitude_eq]
      exact (Real.sqrt_pos.mpr (hpos _)).ne'
    exact mul_ne_zero (hn _ _) (hn _ _)
  mass w x := by
    rw [row_pair, col_pair]
    simp only [TwoCopy.vacuum, Fiber.vector, PiLp.toLp_apply, Fiber.productAmplitude,
      model, W.amplitude_eq, patternAmplitude, mul_pow, Real.sq_sqrt measureReal_nonneg]
    rfl

end PatternWeights
end UniqueCFT.Entropy.Kosaki
end
