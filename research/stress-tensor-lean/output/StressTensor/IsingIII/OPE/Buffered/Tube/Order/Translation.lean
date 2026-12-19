module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Boundary
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition

/-! Extend a scalar vacuum word from the absolute forward tube to the ordered
tube. A common translation places the first event at imaginary time one.
Total momentum conservation makes every other admissible placement equivalent. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction Filter Matrix QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTInfra.Foundation.Tube QFTInfra.Foundation.Minkowski
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (orderedTube)
open scoped Topology

variable {n : ℕ}

/-- Place the first event at imaginary time one, using zero shift for an empty word. -/
def firstShift (z : Position n) : Fin 3 → ℂ :=
  if h : 0 < n then ![Complex.I, 0, 0] - z ⟨0, h⟩ else 0

private theorem translated_gap (v w c : Fin 3 → ℂ) :
    ((fun a => ((v + c) a).im) - (fun a => ((w + c) a).im) : Point 2) =
      (fun a => (v a - w a).im) := by
  funext a
  simp only [Pi.sub_apply, Pi.add_apply, Complex.add_im, Complex.sub_im, add_sub_add_right_eq_sub]

private theorem translated_order {z : Position n} {c : Fin 3 → ℂ}
    (h : (fun i => z i + c) ∈ forwardTube 2 n) : z ∈ orderedTube n := by
  intro i hi
  let k : Fin n := ⟨i.val + 1, hi⟩
  have hg : ((fun a => ((z k + c) a).im) - (fun a => ((z i + c) a).im) : Point 2) ∈
      openFutureCone 2 := h k
  rwa [translated_gap] at hg

private theorem firstShift_mem {z : Position n} (hz : z ∈ orderedTube n) :
    (fun i => z i + firstShift z) ∈ forwardTube 2 n := by
  change ForwardDirection (fun i a => ((z i + firstShift z) a).im)
  intro i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    cases i using Fin.cases with
    | zero =>
      change ((fun a => ((z 0 + firstShift z) a).im) - (0 : Point 2)) ∈ openFutureCone 2
      have h : z 0 + firstShift z = ![Complex.I, 0, 0] := by
        rw [firstShift, dite_eq_left (Nat.succ_pos n)]
        exact add_sub_cancel _ _
      rw [sub_zero, h]
      constructor
      · norm_num
      · norm_num [square, metric, mulVec_diagonal, dotProduct, Fin.sum_univ_succ]
    | succ i =>
      change ((fun a => ((z i.succ + firstShift z) a).im) -
        (fun a => ((z i.castSucc + firstShift z) a).im) : Point 2) ∈ openFutureCone 2
      rw [translated_gap]
      exact hz i.castSucc i.succ.isLt

private theorem translated_pair (z : Position n) (c : Fin 3 → ℂ) {p : Momentum n}
    (hp : p ∈ section43WightmanSpectralRegion 2 n) :
    (∑ i, flattenCLEquiv n (2+1) (fun k => z k + c) i * (p i : ℂ)) =
      ∑ i, flattenCLEquiv n (2+1) z i * (p i : ℂ) := by
  have flat (w : Position n) : (∑ i, flattenCLEquiv n (2+1) w i * (p i : ℂ)) =
      ∑ i, ∑ j, w i j * (p (finProdFinEquiv (i, j)) : ℂ) := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [flattenCLEquiv_apply, Equiv.symm_apply_apply]
  simp only [flat, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  refine add_eq_left.mpr ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h : (∑ i : Fin n, p (finProdFinEquiv (i, j))) = 0 :=
    congrFun (show section43TotalMomentumFlat 2 n p = 0 from hp.2) j
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, h, Complex.ofReal_zero, mul_zero]

/-- The scalar vacuum expectation on the tube of ordered differences. -/
def orderedValue (D : Test 2 n →L[ℂ] ℂ) (z : Position n) : ℂ :=
  point D (fun i => z i + firstShift z)

variable {D : Test 2 n →L[ℂ] ℂ}

/-- Any common translation into the absolute forward tube evaluates the same word. -/
theorem orderedValue_at (hD : HasFourierSupportIn (section43WightmanSpectralRegion 2 n)
    (osiiCanonicalFrequencyDistribution D)) {z : Position n} {c : Fin 3 → ℂ}
    (hc : (fun i => z i + c) ∈ forwardTube 2 n) :
    orderedValue D z = point D (fun i => z i + c) := by
  have hz := firstShift_mem (translated_order (z := z) (c := c) hc)
  change osiiCanonicalFrequencyDistribution D (packet (fun i => z i + firstShift z)) =
    osiiCanonicalFrequencyDistribution D (packet (fun i => z i + c))
  apply hasFourierSupportIn_eqOn hD
  intro p hp
  rw [packet_apply hz hp.1, packet_apply hc hp.1, translated_pair z (firstShift z) hp,
    translated_pair z c hp]

theorem orderedValue_eq (hD : HasFourierSupportIn (section43WightmanSpectralRegion 2 n)
    (osiiCanonicalFrequencyDistribution D)) {z : Position n} (hz : z ∈ forwardTube 2 n) :
    orderedValue D z = point D z := by
  have hc : (fun i => z i + (0 : Fin 3 → ℂ)) ∈ forwardTube 2 n := by
    simpa only [add_zero] using hz
  simpa only [add_zero] using orderedValue_at hD (z := z) (c := 0) hc

theorem orderedValue_shift (hD : HasFourierSupportIn (section43WightmanSpectralRegion 2 n)
    (osiiCanonicalFrequencyDistribution D)) {z : Position n} (hz : z ∈ orderedTube n)
    (c : Fin 3 → ℂ) : orderedValue D (fun i => z i + c) = orderedValue D z := by
  have he : (fun i => z i + c + (firstShift z - c)) = (fun i => z i + firstShift z) := by
    funext i
    rw [add_assoc, add_sub_cancel]
  have hc : (fun i => z i + c + (firstShift z - c)) ∈ forwardTube 2 n := by
    rw [he]
    exact firstShift_mem hz
  rw [orderedValue_at hD (z := fun i => z i + c) (c := firstShift z - c) hc, he]
  rfl

/-- Near any ordered configuration one fixed translation suffices. -/
theorem orderedValue_holomorphic (hD : HasFourierSupportIn (section43WightmanSpectralRegion 2 n)
    (osiiCanonicalFrequencyDistribution D)) :
    DifferentiableOn ℂ (orderedValue D) (orderedTube n) := by
  intro z hz
  let A : Position n → Position n := fun w i => w i + firstShift z
  have hd : Differentiable ℂ A :=
    differentiable_id.add (differentiable_const (c := fun _ : Fin n => firstShift z))
  have hU : forwardTube 2 n ∈ 𝓝 (A z) :=
    (UniqueCFT.Tube.isOpen_tube n).mem_nhds (firstShift_mem hz)
  have h : DifferentiableAt ℂ (point D ∘ A) z :=
    ((point_differentiableOn D).differentiableAt hU).comp z (hd z)
  refine (h.congr_of_eventuallyEq ?_).differentiableWithinAt
  have ha : ∀ᶠ w in 𝓝 z, A w ∈ forwardTube 2 n := hd.continuous.continuousAt hU
  filter_upwards [ha] with w hw
  exact orderedValue_at hD (z := w) (c := firstShift z) hw

#check @firstShift
#print axioms firstShift
#check @orderedValue
#print axioms orderedValue
#check @orderedValue_at
#print axioms orderedValue_at
#check @orderedValue_eq
#print axioms orderedValue_eq
#check @orderedValue_shift
#print axioms orderedValue_shift
#check @orderedValue_holomorphic
#print axioms orderedValue_holomorphic

end StressTensor.IsingIII.OPE.Buffered.Tube
end
