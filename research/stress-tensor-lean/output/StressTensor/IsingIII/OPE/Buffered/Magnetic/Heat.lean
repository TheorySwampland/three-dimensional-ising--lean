module

public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Limit
public import UniqueCFT.Conformal.Radial.LineGeometry
import StressTensor.IsingIII.RealTime.Chain.Magnetic
import StressTensor.Shear.Fusion.Probe

/-! A common positive translation of all magnetic points is exactly
the original magnetic heat semigroup on the reconstructed space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped Topology InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ}
    {X : Config 2 n} {Y : Config 2 m}

open UniqueCFT.Radial (axis)

variable {t : ℝ} {u : ℕ → OrderedTest n} (h : IsMagneticCFTLimit ν z μ R Δ)

private theorem axis_time : axis 0 = Diamond.time := by
  ext i
  fin_cases i <;> simp [Radial.axis,Diamond.time]

theorem Ordered.shift (hX : Ordered X) (ht : 0 ≤ t) :
    Ordered (fun i => X i + t • axis 0) := by
  have he (i : Fin n) : (X i + t • axis 0) 0 = X i 0 + t := by
    rw [axis_time, Wick.physical_time_vec, Pi.add_apply, Wick.timeVec_zero]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · change 0 < (X i + t • Radial.axis 0) 0
    rw [he]
    exact add_pos_of_pos_of_nonneg (hX.1 i) ht
  · change (X i + t • Radial.axis 0) 0 < (X j + t • Radial.axis 0) 0
    rw [he,he]
    exact add_lt_add_left (hX.2 hij) t

theorem Narrows.shift (hu : Narrows X u) (ht : 0 ≤ t) :
    Narrows (fun i => X i + t • axis 0) (fun k => Wick.shiftWord ht (u k)) := by
  intro i
  have hh := Shear.Fusion.pinch_transport (hu i) (timeShiftVec 2 t) one_pos
  rw [one_smul,add_comm] at hh
  simp only [RealTime.Chain.probe_shift] at hh
  rw [axis_time, Wick.physical_time_vec]
  exact hh

/-- Heat evolution translates the whole ordered configuration, with
no factor depending on its length. -/
theorem heat_shift (hX : Ordered X) (ht : 0 ≤ t) :
    (timeHeat R).T t (vector h X) = vector h (fun i => X i + t • axis 0) := by
  obtain ⟨u,hu⟩ := hX.exists_narrowing
  refine tendsto_nhds_unique_of_eventuallyEq
    ((((timeHeat R).T t).continuous.tendsto _).comp (tendsto_vector h hX hu))
    (tendsto_vector h (hX.shift ht) (hu.shift ht)) ?_
  exact Eventually.of_forall fun k =>
    ((Wick.actualPair h.2.1.reconstruction).word_heat ht (u k)).symm

#check @Ordered.shift
#print axioms Ordered.shift
#check @Narrows.shift
#print axioms Narrows.shift
#check @heat_shift
#print axioms heat_shift

end StressTensor.IsingIII.OPE.Buffered.Magnetic
end
