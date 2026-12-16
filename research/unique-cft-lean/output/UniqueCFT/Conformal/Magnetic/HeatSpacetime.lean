module

public import UniqueCFT.Conformal.Magnetic.HeatDilation
public import UniqueCFT.Conformal.Magnetic.HeatWindow
public import UniqueCFT.Conformal.Domain.TraceEstimate
public import UniqueCFT.Conformal.Domain.PlaneBoundary
import Mathlib.MeasureTheory.Integral.Prod

/-! Turning spatial smearing into a spacetime identity at a positive
heat parameter. The exact vacuum formula follows from the strong Wick
boundary value because heat fixes the vacuum. The final change of
variables is volume preserving. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory GNS.Spectrum
open scoped Topology

attribute [local instance] Wick.plane_le

variable (P : Profile) {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R) {f : RealTest}

theorem vacuum_smear (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    GNS.one R f = smear (GNS.timeGroup R time)
      ((P.regular_radial hμ hK).reading.field (Wick.identification hμ hR) f) (GNS.vacuum R) := by
  let D := P.regular_radial hμ hK
  have h := Wick.word_boundary hμ hR (D.estimate hR) D.trace hf []
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact congrArg (smear (GNS.timeGroup R time) (D.reading.field (Wick.identification hμ hR) f))
    (heat_vacuum R time time_future ht.le).symm

private theorem translate_join (t : ℝ) (y : Place) :
    t • time + join 0 y = join t y := by
  ext i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    have ht : time i.succ = 0 := by fin_cases i <;> rfl
    simp [ht]

theorem spacetime_integral (hf : HasCompactSupport (f : Point 2 → ℝ)) (ξ : GNS.space R) :
    (∫ x, f x • GNS.translation R x ξ) =
      ∫ t : ℝ, (GNS.timeGroup R time).U t
        (∫ y : Place, sectionAt t f y • GNS.translation R (join 0 y) ξ) := by
  let F := fun x : Point 2 => f x • GNS.translation R x ξ
  have hs : HasCompactSupport F := hf.smul_right
  have hi : Integrable F :=
    (f.continuous.smul (GNS.continuous_translation R ξ)).integrable_of_hasCompactSupport hs
  have hm := (volume_preserving_piFinSuccAbove (n := 2) (fun _ => ℝ) 0).symm
  have hp := hm.integrable_comp_of_integrable hi
  refine (hm.integral_comp' F).symm.trans ((integral_prod _ hp).trans ?_)
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  let H : Place → GNS.space R := fun y => sectionAt t f y • GNS.translation R (join 0 y) ξ
  have ht := section_mem hf t
  have hH : HasCompactSupport H := ht.2.smul_right
  have hc : Continuous (join 0) := (smooth_join 0).continuous
  have hI : Integrable H :=
    (ht.1.continuous.smul ((GNS.continuous_translation R ξ).comp hc)).integrable_of_hasCompactSupport hH
  change (∫ y : Place, F (join t y)) = (GNS.timeGroup R time).U t (∫ y, H y)
  rw [← ((GNS.timeGroup R time).U t).integral_comp_comm hI]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  change f (join t y) • GNS.translation R (join t y) ξ =
    (GNS.timeGroup R time).U t (f (join t y) • GNS.translation R (join 0 y) ξ)
  rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul, GNS.timeGroup_apply,
    ← ContinuousLinearMap.comp_apply, ← GNS.translation_add, translate_join]

theorem heatedPoint_of_smearing {ψ : ℝ → GNS.space R}
    (hs : ∀ r : ℝ, 0 < r → ∀ u : trials,
      (timeHeat R).T r (magneticVector P hμ hK hR u) =
        ∫ y : Place, u.val y • GNS.translation R (join 0 y) (ψ r)) :
    UniqueCFT.Magnetic.HeatedPoint R ψ := by
  intro r hr f hf
  let D := P.regular_radial hμ hK
  let G := Classical.choice (((D.estimate hR).spatial (Wick.transfer hμ hR)).exists_slice hf)
  have hv : GNS.vacuum R ∈ core (timeHeat R) :=
    ⟨1,zero_lt_one,_,heat_vacuum R time time_future zero_le_one⟩
  have hi := G.integrable hv
  rw [vacuum_smear P hμ hK hR hf, smear, ← ((timeHeat R).T r).integral_comp_comm hi,
    spacetime_integral hf]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  simp only [D, evolved, GNS.timeGroup_vacuum, field_vacuum P hμ hK hR hf,
    (timeHeat R).commute _ hr.le, hs r hr]

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
