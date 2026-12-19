module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Relative.Distribution
public import StressTensor.IsingIII.OPE.Buffered.Tube.Relative.Geometry
import Mathlib.Tactic.Ring

/-! Resolve a shrinking adjacent displacement along one interior ray.
The energy of a single slot need not be positive. Instead, remove the
same fraction of the outer imaginary part as is used on the full ray.
Only the full ray is used in the damping factor. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open QFTInfra.Foundation.Tube

/-- The extra point is displaced from its neighbor in the prescribed order. -/
def insertPoint (b : Bool) (i : Fin n) (z : Position n) (ε : ℝ) (w : Point 2) :
    Position (n+1) :=
  (slot b i).insertNth (z i + offset b ε w) z

/-- Remove a fraction of the imaginary part, retaining every real coordinate. -/
def lower (z : Position n) (t : ℝ) : Position n :=
  fun k a => z k a - (t : ℂ) * ((z k a).im : ℂ) * Complex.I

theorem lower_zero (z : Position n) : lower z 0 = z := by
  funext k a
  simp [lower]

theorem lower_tendsto (z : Position n) :
    Tendsto (lower z) (𝓝[>] 0) (𝓝 z) := by
  have hc : Continuous (lower z) := by unfold lower; fun_prop
  simpa only [lower_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

/-- The full ray in flattened spacetime, determined by a single admissible width. -/
def insertionDirection (b : Bool) (i : Fin n) (z : Position n) (δ : ℝ) : Momentum (n+1) :=
  fun a => (flattenCLEquiv (n+1) (2+1) (insertPoint b i z δ 0) a).im

theorem insertionDirection_mem {b : Bool} {i : Fin n} {z : Position n} {δ : ℝ}
    (h : insertPoint b i z δ 0 ∈ forwardTube 2 (n+1)) :
    insertionDirection b i z δ ∈ ForwardConeFlat 2 (n+1) :=
  flatten_mem h

private theorem entry_insert (b : Bool) (i : Fin n) (z : Position n) (δ t : ℝ)
    (w : Point 2) (k : Fin (n+1)) (a : Fin 3) :
    insertPoint b i z (δ*t) w k a =
      insertPoint b i (lower z t) 0 w k a +
        (t : ℂ) * ((insertPoint b i z δ 0 k a).im : ℂ) * Complex.I := by
  cases k using Fin.succAboveCases (slot b i) with
  | x =>
    by_cases ha : a = 0 <;>
      simp [insertPoint, offset, lower, ha] <;> ring
  | p k =>
    simp only [insertPoint, Fin.insertNth_apply_succAbove, lower, sub_add_cancel]

private theorem phase_insert (b : Bool) (i : Fin n) (z : Position n) (δ t : ℝ)
    (w : Point 2) (p : Momentum (n+1)) :
    Complex.I * (∑ a, flattenCLEquiv (n+1) 3 (insertPoint b i z (δ*t) w) a * (p a : ℂ)) =
      -(t : ℂ) * (etaPairingCLM (insertionDirection b i z δ) p : ℂ) +
        Complex.I * (∑ a, flattenCLEquiv (n+1) 3 (insertPoint b i (lower z t) 0 w) a *
          (p a : ℂ)) := by
  simp only [etaPairingCLM_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [flattenCLEquiv_apply, insertionDirection]
  rw [entry_insert]
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

theorem packet_insert {b : Bool} {i : Fin n} {z : Position n} {δ t : ℝ} {w : Point 2}
    (hz : lower z t ∈ forwardTube 2 n)
    (hw : insertPoint b i z (δ*t) w ∈ forwardTube 2 (n+1))
    {p : Momentum (n+1)} (hp : p ∈ section43WightmanSpectralRegion 2 (n+1)) :
    packet (insertPoint b i z (δ*t) w) p =
      Complex.exp (-(t : ℂ) * (etaPairingCLM (insertionDirection b i z δ) p : ℂ)) *
        (packet (lower z t) (merge (slot b i) i p) *
          Complex.exp (Complex.I * ∑ a, (w a : ℂ) * (child (slot b i) p a : ℂ))) := by
  have ho : offset b 0 w = fun a => (w a : ℂ) := by funext a; simp [offset]
  rw [packet_apply hw hp.1, packet_apply hz (merge_spectrum b i hp).1, phase_insert,
    Complex.exp_add, insertPoint, ho, pair_insert, mul_add Complex.I, Complex.exp_add]

/-- After smearing the relative position the remaining test is the product
of the full spectral damping and the lifted outer packet. -/
theorem integral_packet_insert {b : Bool} {i : Fin n} {z : Position n} {δ t : ℝ}
    (hz : lower z t ∈ forwardTube 2 n)
    (hw : ∀ w, insertPoint b i z (δ*t) w ∈ forwardTube 2 (n+1))
    {p : Momentum (n+1)} (hp : p ∈ section43WightmanSpectralRegion 2 (n+1))
    (g : SchwartzMap (Point 2) ℂ) :
    (∫ w, packet (insertPoint b i z (δ*t) w) p * g w) =
      Complex.exp (-(t : ℂ) * (etaPairingCLM (insertionDirection b i z δ) p : ℂ)) *
        liftTest b i g (packet (lower z t)) p := by
  rw [liftTest_apply, ← physicsFourierFlatCLM_integral, ← integral_const_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [packet_insert hz (hw w) hp, mul_assoc, mul_assoc]

#check @lower_tendsto
#print axioms lower_tendsto
#check @insertionDirection_mem
#print axioms insertionDirection_mem
#check @packet_insert
#print axioms packet_insert
#check @integral_packet_insert
#print axioms integral_packet_insert

end StressTensor.IsingIII.OPE.Buffered.Tube
end
