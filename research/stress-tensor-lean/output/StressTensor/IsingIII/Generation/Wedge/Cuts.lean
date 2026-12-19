module

public import StressTensor.IsingIII.Generation.Wedge.Main
public import StressTensor.IsingIII.PlanePair.Basic
public import StressTensor.IsingIII.RealTime.Separate.Geometry
import StressTensor.IsingIII.RealTime.Unit.Identification
import UniqueCFT.Entropy.Transfer.GermClosure

/-! All bounded cuts of two fixed spatial windows lie in one wedge
commutant. A single closed disk contains both supports and the whole
disk lies in the opposite open wedge. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Wedge

open Metric MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Coupling
open UniqueCFT.Diamond.Domain.Magnetic UniqueCFT.Entropy.Planar
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime
open RealTime.Schur (region opposite)

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} {z : ℝ → NormalizationFactor} {Δ : ℝ}

theorem region_nonempty (e : Circle) (b : Point 2) : (region e b).Nonempty :=
  (Geometry.Wedge.Allowed.zero.nonempty.preimage Diamond.nullFrame.surjective).image
    (Schur.motion e b)

/-- Wedge duality identifies the local generator algebra even after
a common rotation and translation of the two wedges. -/
theorem generated_opposite (h : IsMagneticCFTLimit ν z μ R Δ) (M : Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (e : Circle) (b : Point 2) {δ : ℝ} (hδ : 0 < δ) :
    M.generated hμ δ (opposite e b) = (Edge.localAlg R (region e b)).commutant := by
  let S := Diamond.nullFrame.symm ⁻¹' opposite e b
  let V := Diamond.nullFrame.symm ⁻¹' region e b
  have back (U : Set (Point 2)) :
      Diamond.nullFrame ⁻¹' Diamond.nullFrame.symm ⁻¹' U = U := by
    ext x
    simp only [Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
  have hs : Diamond.nullFrame ⁻¹' S = opposite e b := back _
  have hv : Diamond.nullFrame ⁻¹' V = region e b := back _
  have hsp : ∀ x ∈ S, ∀ y ∈ V, Geometry.Wedge.spacelike x y := by
    intro x hx y hy
    have hw := Separate.spacelike_of_wedge (e := e) (b := b)
      (x := Diamond.nullFrame.symm y) (y := Diamond.nullFrame.symm x) hy hx
    have ht := (Separate.null_spacelike (Diamond.nullFrame.symm y)
      (Diamond.nullFrame.symm x)).mpr hw
    rw [Diamond.nullFrame.apply_symm_apply, Diamond.nullFrame.apply_symm_apply] at ht
    exact Completion.spacelike_swap ht
  have hd : (Modular.Bisognano.magnetic R V).commutant = Modular.Bisognano.magnetic R S := by
    unfold Modular.Bisognano.magnetic
    rw [hv, hs, Schur.duality h e b]
  have he := M.generated_eq_of_dual hμ hδ
    ((Schur.open_opposite e b).preimage Diamond.nullFrame.symm.continuous)
    ((Separate.open_region e b).preimage Diamond.nullFrame.symm.continuous) hsp hd
  unfold Modular.Bisognano.magnetic at he
  rw [Schur.duality h e b]
  rwa [back] at he

/-- A window supported on the disk gives a generator at time zero for
each truncation level, with radius independent of that level. -/
private theorem cut_generator (M : Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {O : Set (Point 2)} {r : ℝ} (hr : 0 < r) (hd : planeLift '' closedBall 0 r ⊆ O)
    (u : Plane.trials) (hu : Plane.region u ⊆ closedBall 0 r) (n : ℕ) :
    PlanePair.cut M hμ u n ∈ M.generator hμ (r + 1) O := by
  let B := Plane.record (lpMeas.aestronglyMeasurable ((Wick.traceProfile hμ).onTrials u)) n
  have hl : AEStronglyMeasurable[localGerm (Plane.region u)]
      (fun ω => Plane.truncate n (Plane.Profile.standard.limit hμ u ω))
      (Probe.law μ p).toMeasure :=
    (Plane.record (mem_lpMeas_iff_aestronglyMeasurable.mp
      ((Wick.traceProfile hμ).limit_local u)) n).measurable
  refine ⟨0, 0, r, hr, lt_add_one _, ?_, B.op,
    ⟨_, B, hl.mono (localGerm_mono hu), rfl⟩, ?_⟩
  · intro w hw
    rw [zero_smul, add_zero]
    exact hd ⟨w, hw, rfl⟩
  rw [Unit.Model.planeOp, neg_zero, (Edge.clock R).zero, one_mul, mul_one]
  rfl

/-- Both supports share the same enclosing disk, hence one opposite
wedge works for every cut of either window. -/
theorem cuts (h : IsMagneticCFTLimit ν z μ R Δ) (M : Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p)) (u v : Plane.trials) :
    ∃ (e : Circle) (b : Point 2),
      (∀ n, PlanePair.cut M hμ u n ∈ (Edge.localAlg R (region e b)).commutant) ∧
      (∀ n, PlanePair.cut M hμ v n ∈ (Edge.localAlg R (region e b)).commutant) := by
  obtain ⟨r₀, h₀⟩ := ((Plane.compact_region u).union (Plane.compact_region v)).isBounded.subset_ball
    (0 : ℂ)
  let r := max r₀ 1
  have hr : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
  have hsub : Plane.region u ∪ Plane.region v ⊆ closedBall 0 r :=
    h₀.trans ((ball_subset_ball (le_max_left _ _)).trans ball_subset_closedBall)
  obtain ⟨b, hb⟩ := enclosing ((isCompact_closedBall (0 : ℂ) r).image continuous_planeLift)
    (-(1 : Circle))
  rw [← Separate.opposite_eq] at hb
  refine ⟨1, b, ?_⟩
  rw [← generated_opposite h M hμ 1 b (hr.trans (lt_add_one _))]
  exact ⟨fun n => (M.generated_le hμ).mp le_rfl _
      (cut_generator M hμ hr hb u (Set.subset_union_left.trans hsub) n),
    fun n => (M.generated_le hμ).mp le_rfl _
      (cut_generator M hμ hr hb v (Set.subset_union_right.trans hsub) n)⟩

end StressTensor.IsingIII.Generation.Wedge
end
