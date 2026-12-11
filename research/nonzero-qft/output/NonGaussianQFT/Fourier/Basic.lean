module

public import NonGaussianQFT.Energy.Covariance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Fourier conventions on the integer lattice and exponential damping. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier

open scoped ComplexConjugate

def phase (θ : Fin 3 → ℝ) (x : Site) : ℂ :=
  Complex.exp (↑(∑ i, θ i * (x i : ℝ)) * Complex.I)
def dispersion (t : ℝ) : ℝ := 2 * (1 - Real.cos t)
def spectrum (G : Site → ℝ) (θ : Fin 3 → ℝ) : ℝ := ∑' x, G x * (phase θ x).re
def wave (u : Profile) (θ : Fin 3 → ℝ) : ℂ := ∑ x ∈ u.support, (u x : ℂ) * phase θ x
def form (G : Site → ℝ) (u v : Profile) : ℝ :=
  ∑ x ∈ u.support, ∑ y ∈ v.support, u x * v y * G (y - x)
def damped (ν : CriticalState) (ρ : ℝ) (x : Site) : ℝ :=
  ρ ^ (∑ i, (x i).natAbs) * spinCorrelation ν x
def slice (G : Site → ℝ) (θ : Fin 3 → ℝ) (i : Fin 3) (n : ℤ) : ℝ :=
  ∑' z : Site, if z i = n then G z * (phase (Function.update θ i 0) z).re else 0
def offset (L : ℕ) (ε : Fin 3 → Bool) : Site := fun i => if ε i then (L:ℤ) else 0
def cornerSign (ε : Fin 3 → Bool) : ℝ := ∏ i, (if ε i then (-1:ℝ) else 1)

@[simp] theorem phase_zero (θ : Fin 3 → ℝ) : phase θ 0 = 1 := by simp [phase]

theorem phase_add (θ : Fin 3 → ℝ) (x y : Site) : phase θ (x + y) = phase θ x * phase θ y := by
  simp only [phase, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib,
    Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_neg (θ : Fin 3 → ℝ) (x : Site) : phase θ (-x) = conj (phase θ x) := by
  simp only [phase, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib,
    Complex.ofReal_neg, neg_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]

theorem phase_sub (θ : Fin 3 → ℝ) (x y : Site) : phase θ (x - y) = phase θ x * conj (phase θ y) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]

@[simp] theorem norm_phase (θ : Fin 3 → ℝ) (x : Site) : ‖phase θ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem abs_phase_re_le (θ : Fin 3 → ℝ) (x : Site) : |(phase θ x).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (norm_phase θ x)

theorem phase_single (θ : Fin 3 → ℝ) (i : Fin 3) (n : ℤ) :
    phase θ (Pi.single i n) = Complex.exp (↑(θ i * (n : ℝ)) * Complex.I) := by
  simp [phase, Pi.single_apply, mul_ite]

theorem wave_shift (z : Site) (u : Profile) (θ : Fin 3 → ℝ) :
    wave (shift z u) θ = phase θ z * wave u θ := by
  simp only [wave, support_shift, Finset.sum_map, Equiv.toEmbedding_apply,
    Equiv.coe_addRight, shift_apply, add_sub_cancel_right, phase_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem wave_eq_linearCombination (u : Profile) (θ : Fin 3 → ℝ) :
    wave u θ = Finsupp.linearCombination ℝ (phase θ) u := by
  simp only [wave, Finsupp.linearCombination_apply, Finsupp.sum, Complex.real_smul]

theorem wave_sub (u v : Profile) (θ : Fin 3 → ℝ) :
    wave (u - v) θ = wave u θ - wave v θ := by
  simp only [wave_eq_linearCombination, map_sub]

theorem norm_one_sub_exp_sq (t : ℝ) : ‖1 - Complex.exp (↑t * Complex.I)‖^2 = dispersion t := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.conj_re, Complex.exp_ofReal_mul_I_re, dispersion]
  ring

theorem dispersion_nonneg (t : ℝ) : 0 ≤ dispersion t := by
  rw [← norm_one_sub_exp_sq]
  exact sq_nonneg _

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier
end
