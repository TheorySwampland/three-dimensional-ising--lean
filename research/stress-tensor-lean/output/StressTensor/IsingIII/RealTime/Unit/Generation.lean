module

public import StressTensor.IsingIII.RealTime.Unit.Wedge
public import StressTensor.IsingIII.RealTime.Unit.Plane
public import UniqueCFT.Conformal.Domain.PlaneCylinder
import UniqueCFT.Entropy.Transfer.GermClosure

/-! Small time translates of bounded local plane multipliers generate an
algebra containing the original magnetic algebra. The inclusion suffices
for testing a closed graph against the opposite magnetic algebra. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Unit.Model

open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Coupling
open UniqueCFT.Entropy.Planar UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Metric

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} (M : Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {O : Set (Point 2)} {N : VonNeumannAlgebra (GNS.space R)} {δ : ℝ}

def planeOp (s : ℝ) (B : Space globalGerm (Probe.law μ p).toMeasure →L[ℂ]
    Space globalGerm (Probe.law μ p).toMeasure) : GNS.space R →L[ℂ] GNS.space R :=
  (Edge.clock R).U s * (M.identification hμ).symm.conjStarAlgEquiv B * (Edge.clock R).U (-s)

theorem planeOp_eq (s : ℝ) (B : Space globalGerm (Probe.law μ p).toMeasure →L[ℂ]
    Space globalGerm (Probe.law μ p).toMeasure) :
    M.planeOp hμ s B = (GNS.translationUnitary R (s • Diamond.time)).conjStarAlgEquiv
      ((M.identification hμ).symm.conjStarAlgEquiv B) := by
  unfold planeOp Edge.clock GNS.timeGroup
  dsimp only
  rw [neg_smul]
  rfl

theorem pull_clock (t : ℝ) :
    M.J.conjStarAlgEquiv.symm ((Edge.clock M.S).U t) = (Edge.clock R).U t := by
  apply ContinuousLinearMap.ext
  intro x
  change M.J.symm ((GNS.timeGroup M.S Diamond.time).U t (M.J x)) = _
  rw [← M.time, LinearIsometryEquiv.symm_apply_apply]

theorem pull_planeOp (s : ℝ) (B : Space globalGerm (Probe.law μ p).toMeasure →L[ℂ]
    Space globalGerm (Probe.law μ p).toMeasure) :
    M.J.conjStarAlgEquiv.symm ((Edge.clock M.S).U s *
      (Wick.identification hμ M.reconstruction).symm.conjStarAlgEquiv B *
      (Edge.clock M.S).U (-s)) = M.planeOp hμ s B := by
  rw [map_mul, map_mul, M.pull_clock, M.pull_clock]
  rfl

theorem cylinder {K : Set ℂ} {I : Set ℝ}
    (h : ∀ x ∈ O, Plane.planar (Plane.foot x) ∈ K ∧ x 0 ∈ I)
    (hm : ∀ s ∈ I, ∀ B ∈ readings globalGerm (localGerm K) (Probe.law μ p).toMeasure,
      M.planeOp hμ s B ∈ N) : Edge.localAlg R O ≤ N := by
  rw [← M.pull_localAlg O, represent_le]
  apply Wick.localAlg_of_readings hμ M.reconstruction h
  intro s hs B hb
  change M.J.conjStarAlgEquiv.symm _ ∈ N
  rw [M.pull_planeOp]
  exact hm s hs B hb

/-- The ambient disk and its time are both physical. An arbitrary upper
bound on its radius is fixed before any region or generator is chosen. -/
def generator (δ : ℝ) (O : Set (Point 2)) : Operators (GNS.space R) :=
  {X | ∃ (s : ℝ) (z : ℂ) (r : ℝ), 0 < r ∧ r < δ ∧
    (∀ w ∈ closedBall z r, planeLift w + s • Diamond.time ∈ O) ∧
    ∃ B ∈ readings globalGerm (localGerm (closedBall z r)) (Probe.law μ p).toMeasure,
      X = M.planeOp hμ s B}

def generated (δ : ℝ) (O : Set (Point 2)) : VonNeumannAlgebra (GNS.space R) :=
  (dual (M.generator hμ δ O)).commutant

theorem generator_selfAdjoint : ∀ X ∈ M.generator hμ δ O, IsSelfAdjoint X := by
  rintro _ ⟨s,z,r,_,_,_,B,hb,rfl⟩
  rw [M.planeOp_eq]
  let J := (M.identification hμ).symm.conjStarAlgEquiv
  let V := (GNS.translationUnitary R (s • Diamond.time)).conjStarAlgEquiv
  change star (V (J B)) = V (J B)
  exact (V.map_star' (J B)).symm.trans (congrArg V ((J.map_star' B).symm.trans
    (congrArg J (readings_selfAdjoint _ hb).star_eq)))

theorem generated_le : M.generated hμ δ O ≤ N ↔ ∀ X ∈ M.generator hμ δ O, X ∈ N :=
  algebra_le (S := fun _ => M.generator hμ δ O) (A := ∅)

private theorem coordinates (x : Point 2) :
    planeLift (Plane.planar (Plane.foot x)) + x 0 • Diamond.time = x := by
  rw [Plane.lift_planar, ← Plane.join_shift, zero_sub, neg_smul, add_assoc, neg_add_cancel, add_zero]

/-- An arbitrarily fine family of disks suffices to test the entire
magnetic algebra on any open region. -/
theorem localAlg_le_generated (hδ : 0 < δ) (ho : IsOpen O) :
    Edge.localAlg R O ≤ M.generated hμ δ O := by
  apply M.generate hμ
  intro x hx
  let z := Plane.planar (Plane.foot x)
  let g := fun y : ℝ × ℂ => planeLift y.2 + y.1 • Diamond.time
  have hg : Continuous g := (continuous_planeLift.comp continuous_snd).add
    (continuous_fst.smul continuous_const)
  have hm : (x 0,z) ∈ g ⁻¹' O := by
    change planeLift (Plane.planar (Plane.foot x)) + x 0 • Diamond.time ∈ O
    rwa [coordinates]
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp (ho.preimage hg) _ hm
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hε hδ)
  let u := fun y : Point 2 => (y 0, Plane.planar (Plane.foot y))
  have hu : Continuous u := (continuous_apply 0).prodMk
    ((show Continuous Plane.planar by unfold Plane.planar; fun_prop).comp Plane.continuous_foot)
  refine ⟨u ⁻¹' ball (x 0,z) r, isOpen_ball.preimage hu, mem_ball_self hr, ?_⟩
  apply M.cylinder hμ (K := closedBall z r) (I := ball (x 0) r)
  · intro y hy
    have ht : dist (u y) (x 0,z) < r := hy
    rw [Prod.dist_eq, max_lt_iff] at ht
    exact ⟨ht.2.le,ht.1⟩
  · intro s hs B hb
    apply (M.generated_le hμ).mp le_rfl
    refine ⟨s,z,r,hr,(lt_min_iff.mp hr').2,?_,B,hb,rfl⟩
    intro w hw
    apply he (a := (s,w))
    rw [mem_ball, Prod.dist_eq]
    exact (max_le (mem_ball.mp hs).le (mem_closedBall.mp hw)).trans_lt (lt_min_iff.mp hr').1

theorem preserve_graph (hδ : 0 < δ) (ho : IsOpen O)
    {K : Submodule ℂ (Double.Space (GNS.space R))}
    (hc : IsClosed (K : Set (Double.Space (GNS.space R))))
    (hg : ∀ X ∈ M.generator hμ δ O, ∀ v ∈ K, Double.diag X v ∈ K)
    {A : GNS.space R →L[ℂ] GNS.space R} (ha : A ∈ Edge.localAlg R O) :
    ∀ v ∈ K, Double.diag A v ∈ K :=
  preserve_relation (M.generator_selfAdjoint hμ) hc hg (M.localAlg_le_generated hμ hδ ho ha)

end StressTensor.IsingIII.RealTime.Unit.Model
end
