module

public import StressTensor.Ward.Spin
public import UniqueCFT.Lattice.Transfer.Slot

/-! Finite noisy reports from the original infinite critical measure.
The direction needs one additional neighbor layer, even when the
observation itself has a sharp outer boundary. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Entropy UniqueCFT.Transfer

/-- The spins needed to differentiate all signals at the observed sites. -/
def stencil (D : Finset Site) : Finset Site :=
  D ∪ D.biUnion fun i => Finset.univ.biUnion fun d : Fin 3 =>
    {i + Pi.single d 1, i - Pi.single d 1}

abbrev State (D : Finset Site) := Pattern (stencil D)
abbrev Space (D : Finset Site) := EuclideanSpace ℝ ↥D

variable (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (u : Site → Point 2) (γ : Site → ℝ)

theorem mem_stencil {i : Site} (hi : i ∈ D) : i ∈ stencil D :=
  Finset.mem_union_left _ hi

theorem plus_mem {i : Site} (hi : i ∈ D) (d : Fin 3) : i + Pi.single d 1 ∈ stencil D :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr
    ⟨d, Finset.mem_univ _, Finset.mem_insert_self _ _⟩⟩)

theorem minus_mem {i : Site} (hi : i ∈ D) (d : Fin 3) : i - Pi.single d 1 ∈ stencil D :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr
    ⟨d, Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩)

/-- Exact marginal of the critical free state, including the halo. -/
def prior : State D → ℝ := atom ν (stencil D)

theorem prior_nonneg (ω : State D) : 0 ≤ prior ν D ω := measureReal_nonneg

theorem prior_total : ∑ ω, prior ν D ω = 1 := UniqueCFT.Entropy.Transfer.sum_pattern ν.val (stencil D)

theorem integral_state (F : State D → ℝ) :
    (∫ σ, F (readPattern (stencil D) σ) ∂ν.val.toMeasure) = ∑ ω, prior ν D ω * F ω :=
  integral_record ν _ F

/-- First-order change in the spin, in lattice coordinates. -/
def change (σ : SpinConfiguration) (i : Site) : ℝ :=
  (∑ d, u i d * Ward.spinDifference 1 d σ i) + γ i * spinValue σ i

/-- Noise is standard in these coordinates. b includes both the unit
conversion and the deterministic observation strength at each site. -/
def rawSignal (σ : SpinConfiguration) : Space D :=
  WithLp.toLp 2 fun i : ↥D => b i.val * spinValue σ i.val

def rawDirection (σ : SpinConfiguration) : Space D :=
  WithLp.toLp 2 fun i : ↥D => b i.val * change u γ σ i.val

def signal : State D → Space D := record (rawSignal D b)
def direction : State D → Space D := record (rawDirection D b u γ)

theorem signal_reads : Reads D (rawSignal D b) := by
  intro σ τ e
  apply congrArg (WithLp.toLp 2)
  funext i
  simp only [spinValue, e i.val i.property]

theorem direction_reads : Reads (stencil D) (rawDirection D b u γ) := by
  intro σ τ e
  apply congrArg (WithLp.toLp 2)
  funext i
  have h (d : Fin 3) : Ward.spinDifference 1 d σ i.val = Ward.spinDifference 1 d τ i.val := by
    simp only [Ward.spinDifference, spinValue, e _ (plus_mem D i.property d),
      e _ (minus_mem D i.property d)]
  simp only [change, h, spinValue, e _ (mem_stencil D i.property)]

@[simp] theorem signal_read (σ : SpinConfiguration) :
    signal D b (readPattern (stencil D) σ) = rawSignal D b σ :=
  ((signal_reads D b).mono (fun _ h => mem_stencil D h)).record_eq σ

@[simp] theorem direction_read (σ : SpinConfiguration) :
    direction D b u γ (readPattern (stencil D) σ) = rawDirection D b u γ σ :=
  (direction_reads D b u γ).record_eq σ

theorem integral_signal_direction (F : Space D → Space D → ℝ) :
    (∫ σ, F (rawSignal D b σ) (rawDirection D b u γ σ) ∂ν.val.toMeasure) =
      ∑ ω, prior ν D ω * F (signal D b ω) (direction D b u γ ω) := by
  simpa only [signal_read, direction_read] using
    integral_state ν D (fun ω => F (signal D b ω) (direction D b u γ ω))

theorem direction_add (v : Site → Point 2) (δ : Site → ℝ) :
    direction D b (u + v) (γ + δ) = direction D b u γ + direction D b v δ := by
  funext ω
  ext i
  simp only [direction, record, rawDirection, change, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, WithLp.ofLp_toLp, PiLp.add_apply]
  ring

theorem direction_smul (c : ℝ) :
    direction D b (c • u) (c • γ) = c • direction D b u γ := by
  funext ω
  ext i
  simp only [direction, record, rawDirection, change, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum, WithLp.ofLp_toLp, PiLp.smul_apply]
  ring

/-- The normalized velocity Au at scale s acts by the exact lattice
velocity A(i-z). The physical distance and the difference step cancel. -/
def velocity (A : Tensor) (z : Site) (i : Site) : Point 2 :=
  A.mulVec (latticePoint 1 (i - z))

theorem velocity_shift (A : Tensor) (z o : Site) :
    velocity A o = velocity A z + (fun _ => velocity A o z) := by
  funext i
  have he : latticePoint 1 (i - o) =
      latticePoint 1 (i - z) + latticePoint 1 (z - o) := by
    rw [← Ward.lattice_add, sub_add_sub_cancel]
  rw [velocity, he, Matrix.mulVec_add]
  rfl

theorem affine_shift (A : Tensor) (z o : Site) :
    direction D b (velocity A o) γ =
      direction D b (velocity A z) γ + direction D b (fun _ => velocity A o z) 0 := by
  rw [← direction_add, add_zero]
  exact congrArg (fun v => direction D b v γ) (velocity_shift A z o)

end StressTensor.Affine
end
