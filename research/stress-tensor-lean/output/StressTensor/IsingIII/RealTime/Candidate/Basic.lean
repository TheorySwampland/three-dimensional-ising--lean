module

public import StressTensor.IsingIII.RealTime.Reflection
public import UniqueCFT.Conformal.Tube.Ordered
public import UniqueCFT.Conformal.Tube.Boundary

/-! A single lower-index tensor insertion and an arbitrary number of scalar
insertions. Relative positions are measured from each scalar to the tensor,
starting with the nearest scalar in imaginary time. Consequently their
Wick values lie in the absolute forward tube, including at order zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Candidate

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.Foundation.Minkowski
open QFTInfra.WickRotationReconstruction
open Filter Matrix UniqueCFT.Radial
open scoped Topology ComplexConjugate

variable {n : ℕ}

abbrev Word (n : ℕ) := Fin 3 → Fin 3 → ComplexConfig 2 n → ℂ

/-- Wick multiplier of a single covariant index. -/
def b (i : Fin 3) : ℂ := if i = 0 then Complex.I else 1

theorem b_mul (i : Fin 3) : b i * b i = metric ℂ 2 i i := by
  by_cases hi : i = 0 <;> simp [b, metric, hi]

theorem b_ne (i : Fin 3) : b i ≠ 0 := by
  by_cases hi : i = 0 <;> simp [b, hi]

theorem b_phase (i j : Fin 3) : (b i * b j) * phase i j = 1 := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [b, phase, hi, hj, pow_two]

theorem b_conj_phase (i j : Fin 3) : b i * b j = conj (phase i j) := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [b, phase, hi, hj, pow_two]

def liftMatrix (L : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => L i j

def act (L : Matrix (Fin 3) (Fin 3) ℂ) (z : ComplexConfig 2 n) : ComplexConfig 2 n :=
  fun k => L *ᵥ z k

/-- Translation of the tensor alone in relative coordinates. -/
def velocity (i : Fin 3) : ComplexConfig 2 n := fun _ => Pi.single i 1

/-- Tube identities in the physical basis. Only real proper orthochronous
matrices occur in the Lorentz law. -/
structure TubeLaw (W : Word n) : Prop where
  holo : ∀ a c, DifferentiableOn ℂ (W a c) (forwardTube 2 n)
  symmetric : ∀ z ∈ forwardTube 2 n, ∀ a c, W a c z = W c a z
  trace : ∀ z ∈ forwardTube 2 n, ∑ i, metric ℂ 2 i i * W i i z = 0
  divergence : ∀ z ∈ forwardTube 2 n, ∀ j,
    ∑ i, metric ℂ 2 i i * fderiv ℂ (W i j) z (velocity i) = 0
  lorentz : ∀ z ∈ forwardTube 2 n, ∀ L, IsProperOrthochronous L → ∀ a c,
    W a c z = ∑ r, ∑ s, (liftMatrix L r a * liftMatrix L s c) *
      W r s (act (liftMatrix L) z)

def slice (W : Word n) (i j : Fin 3) (Y : Config 2 n) : ℂ :=
  (b i * b j) * W i j (wickRotate (-Y))

variable {W : Word n} {Y : Config 2 n}

theorem wick_mem (hm : StrictMono (fun k => -(Y k 0))) (hp : ∀ k, 0 < -(Y k 0)) :
    wickRotate (-Y) ∈ forwardTube 2 n :=
  IsingI.wickRotate_mem_forwardTube fun k => ⟨hp k, fun _ h => hm h⟩

theorem TubeLaw.slice_symmetric (h : TubeLaw W) (hY : wickRotate (-Y) ∈ forwardTube 2 n)
    (i j : Fin 3) : slice W i j Y = slice W j i Y := by
  rw [slice, slice, mul_comm (b i), h.symmetric _ hY]

theorem TubeLaw.slice_trace (h : TubeLaw W) (hY : wickRotate (-Y) ∈ forwardTube 2 n) :
    ∑ i, slice W i i Y = 0 := by
  simpa only [slice, b_mul] using h.trace _ hY

theorem wick_velocity (i : Fin 3) :
    UniqueCFT.Tube.wickLinear n (fun _ => axis i) = b i • velocity i := by
  funext k j
  change wickRotate (fun _ : Fin n => axis i) k j = b i • (Pi.single i 1 : Fin 3 → ℂ) j
  fin_cases i <;> fin_cases j <;> norm_num [wickRotate, b, axis, Pi.single_apply]

/-- Pull the holomorphic derivative back along a real displacement of
the tensor. The two factors of the moving index give the metric sign. -/
theorem TubeLaw.slice_derivative (h : TubeLaw W) (hY : wickRotate (-Y) ∈ forwardTube 2 n)
    (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => slice W i j (fun k => Y k - t • axis i))
      (b j * (metric ℂ 2 i i * fderiv ℂ (W i j) (wickRotate (-Y)) (velocity i))) 0 := by
  let z := fun t : ℝ => -Y + t • (fun _ : Fin n => axis i)
  have hz : HasDerivAt z (fun _ => axis i) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (fun _ : Fin n => axis i)).const_add (-Y)
  have hd := (UniqueCFT.Tube.wickLinear n).hasFDerivAt.comp_hasDerivAt 0 hz
  rw [wick_velocity] at hd
  have ht : (UniqueCFT.Tube.wickLinear n ∘ z) 0 = wickRotate (-Y) := by
    simp only [Function.comp_apply, z, zero_smul, add_zero]
    rfl
  have hw := ((h.holo i j).differentiableAt
    ((UniqueCFT.Tube.isOpen_tube n).mem_nhds (ht.symm ▸ hY))).hasFDerivAt.restrictScalars ℝ
  have he := (hw.comp_hasDerivAt 0 hd).const_mul (b i * b j)
  have heq (t : ℝ) : -(fun k => Y k - t • axis i) = z t := by
    funext k
    simp [z, sub_eq_add_neg, add_comm]
  simp only [slice, heq]
  rw [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul, ht] at he
  rw [← b_mul, show b j * (b i * b i * fderiv ℂ (W i j) (wickRotate (-Y)) (velocity i)) =
    (b i * b j) * (b i * fderiv ℂ (W i j) (wickRotate (-Y)) (velocity i)) by ring]
  exact he

theorem TubeLaw.slice_divergence (h : TubeLaw W) (hY : wickRotate (-Y) ∈ forwardTube 2 n)
    (j : Fin 3) :
    ∑ i, deriv (fun t : ℝ => slice W i j (fun k => Y k - t • axis i)) 0 = 0 := by
  simp_rw [fun i => (h.slice_derivative hY i j).deriv]
  rw [← Finset.mul_sum, h.divergence _ hY j, mul_zero]

end StressTensor.IsingIII.RealTime.Candidate
end
