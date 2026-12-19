module

public import StressTensor.IsingIII.PrimaryField.Exclusion
public import StressTensor.IsingIII.PrimaryField.Reading
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A damped vacuum point on the magnetic Hilbert space gives a
complex sphere state by the inverse magnetic chart, the Wick factors
and the derivative at the center. All factors are invertible. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.PrimaryField

open Filter Set QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D hiding box Site
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField
  (Index Kernel IsPrimaryKernel Reads NoHigherSpin)
open RadialSpin.Intrinsic
open scoped Topology

variable {n ℓ : ℕ} {Δ r : ℝ} {Y : Config 2 n} {c : Point 2} {K : Kernel ℓ}

open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open QFTInfra.Foundation.Tube (forwardTube)
open QFTInfra.WickRotationReconstruction (wickRotate)
open RealTime.Candidate (Event place_last place_wick)
open UniqueCFT.GNS.Spectrum.Wick (timeMirror)
open FieldIdentity (VacuumMap)
open OPE.Buffered.Magnetic (vector)
open scoped InnerProductSpace

open DoubleCone (k k_inv theta)

theorem chart_ordered (hY : Y ∈ box n) :
    OPE.Buffered.Magnetic.Ordered (fun i => k (Kelvin.inv (Y i))) := by
  simpa only [OPE.Buffered.Magnetic.Ordered,inv_one,one_smul] using box_kj_time hY one_pos le_rfl

theorem centered_order (hY : Y ∈ box n) :
    StrictMono (fun i => -(centered Y i 0)) ∧ ∀ i, 1 < -(centered Y i 0) := by
  have he (i : Fin n) : -(centered Y i 0) = k (Kelvin.inv (Y i)) 0 + 1 := by
    rw [centered,Pi.sub_apply,axis_self,k_inv (far_ne (box_radius hY i)) (box_away hY i)]
    change -(k (Y i) 0 - 1) = -(k (Y i) 0) + 1
    ring
  have hh := chart_ordered hY
  simp only [he]
  exact ⟨fun _ _ hij => add_lt_add_left (hh.2 hij) _,fun i => lt_add_of_pos_left _ (hh.1 i)⟩

theorem centered_reflection (hY : Y ∈ box n) :
    (fun i => timeMirror.motion (centered Y i) - axis 0) =
      (fun i => k (Kelvin.inv (Y i))) := by
  funext i
  rw [k_inv (far_ne (box_radius hY i)) (box_away hY i),Radial.Chart.mirror_apply,centered]
  funext j
  fin_cases j <;> simp [theta,axis]

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Λ : Type*} {J : JointField 2 (GNS.space R) Λ}
    {V : JointDistribution 2 Λ} {σ : Λ} {L : Index ℓ → Λ}
    (h : IsMagneticCFTLimit ν z η R Δ) (hJ : J.IsRegular)
variable {a : ℕ → ℝ} (p : NormalizationTest) (ha : IsVanishingMesh a)

local notation "law" => Probe.law η p

/-- The unrotated components, with every Wick phase removed. -/
def pulled (L : Index ℓ → Λ) (v : Index ℓ) : Sphere law :=
  (toPhysical h p ha).symm ((factor v)⁻¹ • damped hJ (L v))

def state (L : Index ℓ → Λ) (v : Index ℓ) : Sphere law :=
  ((2:ℝ)^((ℓ:ℝ)+1)) • mix frame (pulled h hJ p ha L) v

variable (hw : J.Represents V) (hs : JointSpectralSupport V)
    (hm : ∀ v, J.scalarVector σ v = GNS.vector R v) (hσ : J.adjoint σ = σ)
    (hr : Reads V σ L K)

include hw hs hm hσ hr in
theorem pulled_pair (hY : Y ∈ box n) (v : Index ℓ) :
    ⟪embed (exterior h p ha Y),pulled h hJ p ha L v⟫_ℂ =
      (chartWeight Δ Y : ℂ) * K n v (centered Y) := by
  have he := last_value h hJ hw hs hm hσ hr (centered_order hY).1 (centered_order hY).2 v
  rw [centered_reflection hY] at he
  rw [← (toPhysical h p ha).inner_map_map,pulled,LinearIsometryEquiv.apply_symm_apply,
    toPhysical_exterior h p ha (box_injective hY) (box_radius hY) (chart_ordered hY),
    ← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,inner_smul_right,he,
    inv_mul_cancel_left₀ (factor_ne v)]
  rfl

theorem scalar_inner {μ : FieldLaw} (x y : Sphere μ) (t : ℝ) :
    ⟪x,t • y⟫_ℂ = (t : ℂ) * ⟪x,y⟫_ℂ :=
  (((innerSL ℂ x).restrictScalars ℝ).map_smul t y).trans Complex.real_smul

include hw hs hm hσ hr in
theorem state_observes (hK : IsPrimaryKernel Δ ℓ K) :
    Observes h p ha K (state h hJ p ha L) := by
  intro n Y hY v
  rw [kernel_chart hK hY v,state,scalar_inner,mix,inner_sum,
    Complex.ofReal_mul,mul_assoc]
  apply congrArg ((((2:ℝ)^((ℓ:ℝ)+1) : ℝ) : ℂ) * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [scalar_inner,pulled_pair h hJ p ha hw hs hm hσ hr hY w,mul_left_comm]

theorem state_injective (hz : state h hJ p ha L = 0) (v : Index ℓ) :
    damped hJ (L v) = 0 := by
  have hm : mix frame (pulled h hJ p ha L) = 0 := by
    funext w
    exact (smul_eq_zero.mp (show ((2:ℝ)^((ℓ:ℝ)+1)) •
      mix frame (pulled h hJ p ha L) w = 0 from congrFun hz w)).resolve_left
        (Real.rpow_pos_of_pos two_pos _).ne'
  have hp : pulled h hJ p ha L = 0 :=
    mix_injective frame_orthogonal (hm.trans (mix_zero frame).symm)
  have he := congrArg (toPhysical h p ha) (show pulled h hJ p ha L v = 0 from congrFun hp v)
  rw [pulled,LinearIsometryEquiv.apply_symm_apply,map_zero] at he
  exact (smul_eq_zero.mp he).resolve_left (inv_ne_zero (factor_ne v))

include h hw hs hm hσ hr in
theorem damped_zero (hℓ : 3 ≤ ℓ) (hK : IsPrimaryKernel Δ ℓ K) (v : Index ℓ) :
    damped hJ (L v) = 0 := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨a,_,ha,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let hmesh : IsVanishingMesh a := ⟨ha,ht⟩
  exact state_injective h hJ p hmesh
    (observed_zero h p hmesh hℓ hK (state_observes h hJ p hmesh hw hs hm hσ hr hK)) v

end StressTensor.IsingIII.PrimaryField
end

set_option pp.proofs true

#check @StressTensor.IsingIII.PrimaryField.chart_ordered
#check @StressTensor.IsingIII.PrimaryField.centered_order
#check @StressTensor.IsingIII.PrimaryField.centered_reflection
#check @StressTensor.IsingIII.PrimaryField.pulled
#check @StressTensor.IsingIII.PrimaryField.state
#check @StressTensor.IsingIII.PrimaryField.pulled_pair
#check @StressTensor.IsingIII.PrimaryField.state_observes
#check @StressTensor.IsingIII.PrimaryField.state_injective
#check @StressTensor.IsingIII.PrimaryField.damped_zero
#check @StressTensor.IsingIII.PrimaryField.scalar_inner

#print axioms StressTensor.IsingIII.PrimaryField.chart_ordered
#print axioms StressTensor.IsingIII.PrimaryField.centered_order
#print axioms StressTensor.IsingIII.PrimaryField.centered_reflection
#print axioms StressTensor.IsingIII.PrimaryField.pulled
#print axioms StressTensor.IsingIII.PrimaryField.state
#print axioms StressTensor.IsingIII.PrimaryField.pulled_pair
#print axioms StressTensor.IsingIII.PrimaryField.state_observes
#print axioms StressTensor.IsingIII.PrimaryField.state_injective
#print axioms StressTensor.IsingIII.PrimaryField.damped_zero
#print axioms StressTensor.IsingIII.PrimaryField.scalar_inner
