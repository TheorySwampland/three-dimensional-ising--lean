module

public import StressTensor.Pointwise.Cut
public import StressTensor.Pointwise.Rotation
public import StressTensor.Continuity
import NonzeroQFT.AngularDensityUniqueness

/-! All separated mixed point kernels are jointly real analytic. The proof
uses the ordinary lattice moments and only rigid motions of the primaries.
It does not differentiate the assumed convergence on moving sites. -/

@[expose] public section
noncomputable section
namespace StressTensor.Pointwise

open Filter Set QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isOpen_setOf_injective_config)
open scoped Topology

variable {n k m : ℕ} {K : MixedKernel} {ν : CriticalState}
    {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}

private def actionMap (Q : Tensor) (n : ℕ) : Config 2 n →L[ℝ] Config 2 n where
  toFun := acted Q
  map_add' p q := by funext i; exact Matrix.mulVec_add Q (p i) (q i)
  map_smul' c p := by funext i; exact Matrix.mulVec_smul Q c (p i)
  cont := acted_continuous Q

private def appendMap (k m : ℕ) : (Config 2 k × Config 2 m) →L[ℝ] Config 2 (k+m) where
  toFun p := Fin.append p.1 p.2
  map_add' p q := by funext i; cases i using Fin.addCases <;> simp
  map_smul' c p := by funext i; cases i using Fin.addCases <;> simp
  cont := Fin.continuous_append k m

theorem entry_analytic (hm : MovingLimit ν z ℓ K) (he : Rigid K)
    (A : Fin k → Tensor) {x : Config 2 (k+m)} (hx : Function.Injective x) :
    AnalyticAt ℝ (entry K m A) x := by
  obtain ⟨Q,hQ,hq⟩ := exists_distinct_rotation hx
  have hg := analytic_ordered hm he hm.regular (fun i => transform Q (A i))
    (m := m) (x := acted Q x) hq
  refine (hg.comp (x := x) ((actionMap Q _).analyticAt x)).congr ?_
  filter_upwards [(isOpen_setOf_injective_config _ _).mem_nhds hx] with y hy
  exact entry_acted he A hy hQ

theorem analytic (hm : MovingLimit ν z ℓ K) (he : Rigid K)
    (k m : ℕ) (A : Fin k → Tensor) :
    AnalyticOnNhd ℝ (fun p : Config 2 k × Config 2 m => K k m p.1 p.2 A)
      {p | IsSeparated p.1 p.2} := by
  intro p hp
  have ha := entry_analytic hm he A (m := m) (x := Fin.append p.1 p.2) hp
  refine (ha.comp (x := p) ((appendMap k m).analyticAt p)).congr ?_
  exact Eventually.of_forall fun r => by
    change K k m (unpack (Fin.append r.1 r.2)).1 (unpack (Fin.append r.1 r.2)).2 A = _
    rw [unpack_append]

theorem smooth_of_rigid (hm : MovingLimit ν z ℓ K) (he : Rigid K) : IsSmoothOffDiagonal K :=
  fun k m A p hp => (analytic hm he k m A p hp).contDiffAt.contDiffWithinAt

/-- The regularity clause for the very same mixed kernel. -/
theorem smooth {Δ : ℝ} (hm : MovingLimit ν z ℓ K) (hp : IsPrimary Δ K) :
    IsSmoothOffDiagonal K :=
  smooth_of_rigid hm (rigid_of_primary hp)

end StressTensor.Pointwise
end
