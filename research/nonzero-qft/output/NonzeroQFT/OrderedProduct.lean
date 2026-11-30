module

public import NonzeroQFT.OrderedProductTelescope
public import NonzeroQFT.SpectralMultiplier
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Bounded ordered insertion products on the strict coordinate tubes (A37–A38). -/

@[expose] public section
noncomputable section

open Set
open scoped InnerProductSpace

namespace NonzeroQFT

open ConstructiveQFT.Model.Ising3D.ScalingLimit

local notation "Z" => (Fin 3 → ℂ)

/-- Real translation along the time direction, in the native spectral frame. -/
def orderedTimeShift (t : ℝ) : Z := Pi.single 0 (t : ℂ)

theorem coordinateTubeMargin_sub_orderedTimeShift (z : Z) (t : ℝ) :
    coordinateTubeMargin 0 (z - orderedTimeShift t) = coordinateTubeMargin 0 z - t := by
  simp [coordinateTubeMargin_zero, orderedTimeShift, Pi.sub_apply]
  ring

/-- The consecutive differences retain the given order of points. -/
def orderedPointGap {n : ℕ} (z : Fin (n + 1) → Z) (j : Fin n) : Z :=
  z j.succ - z j.castSucc

/-- Tube in the gap variables for the vacuum matrix element. -/
def orderedGapTube (n : ℕ) (t : ℝ) : Set (Fin n → Z) :=
  {z | ∀ j, t < coordinateTubeMargin 0 (z j)}

/-- Tube in the absolute point variables, including the initial half delay. -/
def orderedPointTube (n : ℕ) (t : ℝ) : Set (Fin (n + 1) → Z) :=
  {z | t / 2 < coordinateTubeMargin 0 (z 0) ∧
    orderedPointGap z ∈ orderedGapTube n t}

section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The first insertion has no preceding interval in the vacuum amplitude. -/
def orderedMomentFactors {n : ℕ} (Q : Z → H →L[ℂ] H) (A : H →L[ℂ] H) (t : ℝ)
    (gaps : Fin n → Z) : Fin (n + 1) → H →L[ℂ] H :=
  Fin.cases A (fun j => (Q (gaps j - orderedTimeShift t)).comp A)

/-- The first half interval precedes the first insertion in the point vector. -/
def orderedPointFactors {n : ℕ} (Q : Z → H →L[ℂ] H) (A : H →L[ℂ] H) (t : ℝ)
    (z : Fin (n + 1) → Z) : Fin (n + 1) → H →L[ℂ] H :=
  Fin.cases ((Q (z 0 - orderedTimeShift (t / 2))).comp A)
    (fun j => (Q (orderedPointGap z j - orderedTimeShift t)).comp A)

/-- The finite-cutoff point vector in (A38), storing the point coordinates in time order. -/
def orderedPointCutoff {n : ℕ} (Q : Z → H →L[ℂ] H) (A : H →L[ℂ] H) (v : H) (t : ℝ)
    (z : Fin (n + 1) → Z) : H :=
  orderedApply (orderedPointFactors Q A t z) v

theorem norm_orderedMomentFactors_le
    {n : ℕ} (Q : Z → H →L[ℂ] H)
    (hQ : ∀ z, 0 < coordinateTubeMargin 0 z → ‖Q z‖ ≤ 1)
    (A : H →L[ℂ] H) {R : ℝ} (hA : ‖A‖ ≤ R) {t : ℝ}
    {gaps : Fin n → Z} (hz : gaps ∈ orderedGapTube n t) (j : Fin (n + 1)) :
    ‖orderedMomentFactors Q A t gaps j‖ ≤ R := by
  refine Fin.cases hA (fun k => ?_) j
  have hmargin : 0 < coordinateTubeMargin 0 (gaps k - orderedTimeShift t) := by
    rw [coordinateTubeMargin_sub_orderedTimeShift]
    exact sub_pos.mpr (hz k)
  exact ((Q (gaps k - orderedTimeShift t)).opNorm_comp_le A).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hQ _ hmargin)).trans hA)

theorem norm_orderedPointFactors_le
    {n : ℕ} (Q : Z → H →L[ℂ] H)
    (hQ : ∀ z, 0 < coordinateTubeMargin 0 z → ‖Q z‖ ≤ 1)
    (A : H →L[ℂ] H) {R : ℝ} (hA : ‖A‖ ≤ R) {t : ℝ}
    {z : Fin (n + 1) → Z} (hz : z ∈ orderedPointTube n t) (j : Fin (n + 1)) :
    ‖orderedPointFactors Q A t z j‖ ≤ R := by
  have hz0 : 0 < coordinateTubeMargin 0 (z 0 - orderedTimeShift (t / 2)) := by
    rw [coordinateTubeMargin_sub_orderedTimeShift]
    exact sub_pos.mpr hz.1
  refine Fin.cases ?_ (fun k => ?_) j
  · exact ((Q (z 0 - orderedTimeShift (t / 2))).opNorm_comp_le A).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hQ _ hz0)).trans hA)
  · exact norm_orderedMomentFactors_le Q hQ A hA hz.2 k.succ

/-- The norm bound for the entire finite-cutoff point vector. -/
theorem norm_orderedPointCutoff_le
    {n : ℕ} (Q : Z → H →L[ℂ] H)
    (hQ : ∀ z, 0 < coordinateTubeMargin 0 z → ‖Q z‖ ≤ 1)
    (A : H →L[ℂ] H) (v : H) {R : ℝ} (hA : ‖A‖ ≤ R) {t : ℝ}
    {z : Fin (n + 1) → Z} (hz : z ∈ orderedPointTube n t) :
    ‖orderedPointCutoff Q A v t z‖ ≤ R ^ (n + 1) * ‖v‖ :=
  norm_orderedApply_le _ v ((norm_nonneg _).trans hA) (norm_orderedPointFactors_le Q hQ A hA hz)

theorem differentiableOn_orderedMomentFactors {n : ℕ} {Q : Z → H →L[ℂ] H}
    (hQ : DifferentiableOn ℂ Q {z | 0 < coordinateTubeMargin 0 z})
    (A : H →L[ℂ] H) (t : ℝ) (j : Fin (n + 1)) :
    DifferentiableOn ℂ (fun z => orderedMomentFactors Q A t z j) (orderedGapTube n t) := by
  refine Fin.cases (differentiableOn_const A) (fun k => ?_) j
  apply DifferentiableOn.clm_comp _ (differentiableOn_const A)
  refine hQ.comp (by fun_prop) (fun z hz => ?_)
  change 0 < coordinateTubeMargin 0 (z k - orderedTimeShift t)
  rw [coordinateTubeMargin_sub_orderedTimeShift]
  exact sub_pos.mpr (hz k)

theorem differentiableOn_orderedPointFactors {n : ℕ} {Q : Z → H →L[ℂ] H}
    (hQ : DifferentiableOn ℂ Q {z | 0 < coordinateTubeMargin 0 z})
    (A : H →L[ℂ] H) (t : ℝ) (j : Fin (n + 1)) :
    DifferentiableOn ℂ (fun z => orderedPointFactors Q A t z j) (orderedPointTube n t) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · apply DifferentiableOn.clm_comp _ (differentiableOn_const A)
    refine hQ.comp (by fun_prop) (fun z hz => ?_)
    change 0 < coordinateTubeMargin 0 (z 0 - orderedTimeShift (t / 2))
    rw [coordinateTubeMargin_sub_orderedTimeShift]
    exact sub_pos.mpr hz.1
  · apply DifferentiableOn.clm_comp _ (differentiableOn_const A)
    refine hQ.comp (by unfold orderedPointGap; fun_prop) (fun z hz => ?_)
    change 0 < coordinateTubeMargin 0 (orderedPointGap z k - orderedTimeShift t)
    rw [coordinateTubeMargin_sub_orderedTimeShift]
    exact sub_pos.mpr (hz.2 k)

/-- The point vector is holomorphic throughout the tube with its real delay. -/
theorem differentiableOn_orderedPointCutoff {n : ℕ} {Q : Z → H →L[ℂ] H}
    (hQ : DifferentiableOn ℂ Q {z | 0 < coordinateTubeMargin 0 z})
    (A : H →L[ℂ] H) (v : H) (t : ℝ) :
    DifferentiableOn ℂ (orderedPointCutoff (n := n) Q A v t) (orderedPointTube n t) :=
  differentiableOn_orderedApply (differentiableOn_orderedPointFactors hQ A t) v

end

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The finite-cutoff vacuum matrix element in (A37). -/
def orderedMomentCutoff {n : ℕ} (Q : Z → H →L[ℂ] H) (A : H →L[ℂ] H) (v : H) (t : ℝ)
    (gaps : Fin n → Z) : ℂ :=
  ⟪v, orderedApply (orderedMomentFactors Q A t gaps) v⟫_ℂ

theorem norm_orderedMomentCutoff_le {n : ℕ} (Q : Z → H →L[ℂ] H)
    (hQ : ∀ z, 0 < coordinateTubeMargin 0 z → ‖Q z‖ ≤ 1)
    (A : H →L[ℂ] H) (v : H) {R : ℝ} (hA : ‖A‖ ≤ R) {t : ℝ}
    {gaps : Fin n → Z} (hz : gaps ∈ orderedGapTube n t) :
    ‖orderedMomentCutoff Q A v t gaps‖ ≤ R ^ (n + 1) * ‖v‖ ^ 2 := by
  refine (norm_inner_le_norm _ _).trans ?_
  calc
    _ ≤ ‖v‖ * (R ^ (n + 1) * ‖v‖) := mul_le_mul_of_nonneg_left
      (norm_orderedApply_le _ v ((norm_nonneg _).trans hA)
        (norm_orderedMomentFactors_le Q hQ A hA hz)) (norm_nonneg _)
    _ = _ := by ring

/-- The vacuum matrix element is holomorphic throughout the delayed gap tube. -/
theorem differentiableOn_orderedMomentCutoff {n : ℕ} {Q : Z → H →L[ℂ] H}
    (hQ : DifferentiableOn ℂ Q {z | 0 < coordinateTubeMargin 0 z})
    (A : H →L[ℂ] H) (v : H) (t : ℝ) :
    DifferentiableOn ℂ (orderedMomentCutoff (n := n) Q A v t) (orderedGapTube n t) :=
  (innerSL ℂ v).differentiable.comp_differentiableOn
    (differentiableOn_orderedApply (differentiableOn_orderedMomentFactors hQ A t) v)

end

end NonzeroQFT
