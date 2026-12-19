module

public import StressTensor.IsingIII.PrimaryField.Chart
public import StressTensor.IsingIII.OPE.Buffered.Tube.Last
import Mathlib.Tactic.Linarith

/-! The tensor is the last letter of the absolute tube word. The
preceding magnetic indices are reversed. A real Euclidean anchor,
chosen for each configuration, makes every Wick time positive. -/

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

def factor (v : Index ℓ) : ℂ := ∏ i, if v i = 0 then -Complex.I else 1

theorem factor_ne (v : Index ℓ) : factor v ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun i _ => by split <;> simp

def shifted (Y : Config 2 n) (x : Point 2) : Config 2 (n+1) :=
  Fin.snoc (fun i : Fin n => Y i.rev + x) x

theorem exists_shift (Y : Config 2 n) :
    ∃ x : Point 2, 0 < x 0 ∧ ∀ i, 0 < (Y i + x) 0 := by
  let t := ∑ i, |Y i 0|
  refine ⟨(1+t) • axis 0,?_,?_⟩
  · have hp : 0 ≤ t := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [Pi.smul_apply,axis_self,smul_eq_mul,mul_one]
    exact add_pos_of_pos_of_nonneg one_pos hp
  intro i
  have hu : |Y i 0| ≤ t := Finset.single_le_sum (f := fun j => |Y j 0|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  rw [Pi.add_apply,Pi.smul_apply,axis_self,smul_eq_mul,mul_one]
  linarith only [hu, neg_le_abs (Y i 0)]

theorem shifted_mem (hY : StrictMono (fun i => -(Y i 0))) (hn : ∀ i, Y i 0 < 0)
    {x : Point 2} (hx : 0 < x 0) (hp : ∀ i, 0 < (Y i + x) 0) :
    wickRotate (shifted Y x) ∈ forwardTube 2 (n+1) := by
  apply IsingI.wickRotate_mem_forwardTube
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [shifted, Fin.snoc_last]
    exact ⟨hx,fun j hj => ((Fin.le_last j).not_gt hj).elim⟩
  rw [shifted,Fin.snoc_castSucc]
  refine ⟨hp _,fun j => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [Fin.snoc_last, Pi.add_apply]
    exact fun _ => add_lt_of_neg_left _ (hn _)
  intro hij
  rw [Fin.snoc_castSucc, Pi.add_apply, Pi.add_apply]
  exact add_lt_add_left (neg_lt_neg_iff.mp
    (hY (Fin.rev_lt_rev.mpr (Fin.castSucc_lt_castSucc_iff.mp hij)))) _

def wickEvent (x : Point 2) : Event := wickRotate (fun _ : Fin 1 => x) 0

theorem wick_place (Y : Config 2 n) (x : Point 2) :
    RealTime.Candidate.place (wickRotate (-Y)) (wickEvent x) = wickRotate (shifted Y x) := by
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [place_last]
    funext j
    simp only [wickEvent,wickRotate,shifted,Fin.snoc_last]
  rw [place_wick]
  funext j
  simp only [Pi.add_apply,wickEvent,wickRotate,shifted,Fin.snoc_castSucc,Complex.ofReal_add]
  split <;> ring

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Λ : Type*} {J : JointField 2 (GNS.space R) Λ}
    {V : JointDistribution 2 Λ} {σ : Λ} {L : Index ℓ → Λ}
    (h : IsMagneticCFTLimit ν z η R Δ) (hJ : J.IsRegular)

def damped (l : Λ) : GNS.space R := (VacuumMap.ofJoint J hJ l).damped 1

variable (hw : J.Represents V) (hs : JointSpectralSupport V)
    (hm : ∀ v, J.scalarVector σ v = GNS.vector R v) (hσ : J.adjoint σ = σ)
    (hr : Reads V σ L K)

include hw hs hm hσ hr in
theorem last_value (hY : StrictMono (fun i => -(Y i 0))) (hn : ∀ i, 1 < -(Y i 0))
    (v : Index ℓ) :
    ⟪vector h (fun i => timeMirror.motion (Y i) - axis 0),damped hJ (L v)⟫_ℂ =
      factor v * K n v Y := by
  obtain ⟨F,hF,hb,he⟩ := hr n v
  obtain ⟨x,hx,hp⟩ := exists_shift Y
  have ht (i : Fin n) : Y i 0 < 0 := neg_pos.mp (zero_lt_one.trans (hn i))
  have ha : RealTime.Candidate.place (wickRotate (-Y)) (wickEvent x) ∈ forwardTube 2 (n+1) :=
    (wick_place Y x).symm ▸ shifted_mem hY ht hx hp
  have hv := OPE.Buffered.Tube.last_at h hJ hw hs hm hσ (S := fun _ _ => L v)
    (F := fun _ _ => F) (fun _ _ => ⟨hF,fun f _ => hb f⟩) Y hY hn ha 0 0
  rw [wick_place] at hv
  exact hv.trans (he Y hY ht x hx hp)

end StressTensor.IsingIII.PrimaryField
end

set_option pp.proofs true

#check @StressTensor.IsingIII.PrimaryField.factor
#check @StressTensor.IsingIII.PrimaryField.factor_ne
#check @StressTensor.IsingIII.PrimaryField.shifted
#check @StressTensor.IsingIII.PrimaryField.exists_shift
#check @StressTensor.IsingIII.PrimaryField.shifted_mem
#check @StressTensor.IsingIII.PrimaryField.wickEvent
#check @StressTensor.IsingIII.PrimaryField.wick_place
#check @StressTensor.IsingIII.PrimaryField.damped
#check @StressTensor.IsingIII.PrimaryField.last_value

#print axioms StressTensor.IsingIII.PrimaryField.factor
#print axioms StressTensor.IsingIII.PrimaryField.factor_ne
#print axioms StressTensor.IsingIII.PrimaryField.shifted
#print axioms StressTensor.IsingIII.PrimaryField.exists_shift
#print axioms StressTensor.IsingIII.PrimaryField.shifted_mem
#print axioms StressTensor.IsingIII.PrimaryField.wickEvent
#print axioms StressTensor.IsingIII.PrimaryField.wick_place
#print axioms StressTensor.IsingIII.PrimaryField.damped
#print axioms StressTensor.IsingIII.PrimaryField.last_value
