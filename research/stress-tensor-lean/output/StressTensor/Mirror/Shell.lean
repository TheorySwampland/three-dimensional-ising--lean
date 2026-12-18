module

public import UniqueCFT.Lattice.Transfer.Family
public import UniqueCFT.Lattice.Signed.Prediction
public import UniqueCFT.Entropy.Kosaki.GermPrediction

/-!
# Prediction from a genuine one-layer spin record

The record is at floor(t) + 1, immediately outside the closed cube of
radius t. The critical free Gibbs separation theorem gives the tower
property on all fixed inner readings although the shell spaces themselves
are not nested.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTModel.Ising3D
open UniqueCFT.Mixing UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki
open UniqueCFT.Transfer (reads_pattern shell mem_shell separates_shell)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped RealInnerProductSpace

abbrev Ambient (ν : CriticalState) := Lp ℝ 2 ν.val.toMeasure

/-- Exterior shell of the closed cube at the lattice origin. -/
def rim (t : ℝ) : Finset Site := shell 0 (⌊t⌋₊ + 1)

theorem mem_rim {t : ℝ} {i : Site} : i ∈ rim t ↔ latticeRadius i = ⌊t⌋₊ + 1 := by
  simp only [rim, mem_shell, sub_zero]

/-- Site-by-site support bound for a finite reading. -/
def Inside (t : ℝ) (S : Finset Site) : Prop := ∀ i ∈ S, latticeRadius i ≤ ⌊t⌋₊

variable {S T : Finset Site} {F H : SpinConfiguration → ℝ}
    {s t : ℝ} {ν : CriticalState}

theorem Inside.mono (h : Inside s S) (hst : s ≤ t) : Inside t S :=
  fun i hi => (h i hi).trans (Nat.floor_mono hst)

/-- The ambient vector of an actual spin cylinder. -/
def reading (ν : CriticalState) (hF : SpinLocal S F) : Ambient ν :=
  (hF.memLp_two ν.val).toLp F

theorem reading_ae (ν : CriticalState) (hF : SpinLocal S F) :
    reading ν hF =ᵐ[ν.val.toMeasure] F := (hF.memLp_two ν.val).coeFn_toLp

theorem reading_norm_sq (ν : CriticalState) (hF : SpinLocal S F) :
    ‖reading ν hF‖ ^ 2 = ∫ σ, F σ ^ 2 ∂ν.val.toMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [reading_ae ν hF] with σ h
  rw [h, Real.inner_apply, sq]

/-- Orthogonal projection to the full finite exterior shell. -/
def Q (ν : CriticalState) (t : ℝ) : Ambient ν →L[ℝ] Ambient ν :=
  (recordSpace ν.val.toMeasure (reads_pattern (rim t)).measurable).starProjection

theorem Q_norm_le (t : ℝ) (u : Ambient ν) : ‖Q ν t u‖ ≤ ‖u‖ :=
  (recordSpace ν.val.toMeasure (reads_pattern (rim t)).measurable).norm_starProjection_apply_le u

theorem Q_eq (ν : CriticalState) (t : ℝ) (hF : SpinLocal S F) :
    Q ν t (reading ν hF) = recordMap ν.val.toMeasure (reads_pattern (rim t)).measurable
      (recordMean ν.val S (rim t) F) := by
  apply record_projection_eq_of_pair
  intro g
  have hg : SpinLocal (rim t) (fun σ => g (readPattern (rim t) σ)) :=
    fun σ τ h => congrArg g (reads_pattern (rim t) σ τ h)
  refine Eq.trans ?_ (recordPrediction_pair ν.val hF hg).symm
  apply integral_congr_ae
  filter_upwards [reading_ae ν hF] with σ he
  rw [he]

theorem Q_ae (ν : CriticalState) (t : ℝ) (hF : SpinLocal S F) :
    Q ν t (reading ν hF) =ᵐ[ν.val.toMeasure] recordPrediction ν.val S (rim t) F := by
  rw [Q_eq]
  exact recordMap_ae _ _ _

/-- The shell can replace any inner reading against all finite exterior
tests, including tests that depend on the entire shell itself. -/
theorem Q_pair (ν : CriticalState) (hF : SpinLocal S F) (hH : SpinLocal T H)
    (hs : Inside t S) (ht : ∀ i ∈ T, ⌊t⌋₊ < latticeRadius i) :
    (∫ σ, Q ν t (reading ν hF) σ * H σ ∂ν.val.toMeasure) =
      ∫ σ, F σ * H σ ∂ν.val.toMeasure := by
  have sep := separates_shell ν (o := 0) (s := ⌊t⌋₊ + 1) (A := S) (B := T)
    (fun i hi => by rw [sub_zero]; exact Nat.lt_succ_of_le (hs i hi))
    (fun i hi => by rw [sub_zero]; exact ht i hi)
  refine Eq.trans ?_ (recordPrediction_separated ν sep hF hH)
  apply integral_congr_ae
  filter_upwards [Q_ae ν t hF] with σ he
  rw [he]
  rfl

/-- A second projection to a more distant shell forgets the first one. -/
theorem Q_tower (ν : CriticalState) (hF : SpinLocal S F) (hs : Inside s S) (hst : s ≤ t) :
    Q ν t (Q ν s (reading ν hF)) = Q ν t (reading ν hF) := by
  conv_rhs => rw [Q_eq]
  apply record_projection_eq_of_pair
  intro g
  have hg : SpinLocal (rim t) (fun σ => g (readPattern (rim t) σ)) :=
    fun σ τ h => congrArg g (reads_pattern (rim t) σ τ h)
  have hall (i : Site) (hi : i ∈ rim t) : ⌊s⌋₊ < latticeRadius i := by
    rw [mem_rim.mp hi]
    exact Nat.lt_succ_of_le (Nat.floor_mono hst)
  exact (Q_pair ν hF hg hs hall).trans
    (recordPrediction_pair ν.val hF hg).symm

theorem Q_antitone (ν : CriticalState) (hF : SpinLocal S F) (hs : Inside s S) (hst : s ≤ t) :
    ‖Q ν t (reading ν hF)‖ ≤ ‖Q ν s (reading ν hF)‖ := by
  rw [← Q_tower ν hF hs hst]
  exact Q_norm_le _ _

theorem Q_difference (ν : CriticalState) (hF : SpinLocal S F) (hH : SpinLocal T H)
    (hs : Inside s S) (ht : Inside s T) (hst : s ≤ t) (c : ℝ) :
    ‖Q ν t (reading ν hF) - c • Q ν t (reading ν hH)‖ ≤
      ‖Q ν s (reading ν hF) - c • Q ν s (reading ν hH)‖ := by
  have h := Q_norm_le t (Q ν s (reading ν hF) - c • Q ν s (reading ν hH))
  rwa [map_sub, map_smul, Q_tower ν hF hs hst, Q_tower ν hH ht hst] at h

end StressTensor.Mirror
end
