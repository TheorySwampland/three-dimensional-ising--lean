module

public import StressTensor.Moving
public import StressTensor.Template
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Ward
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Changing the two shear units at a fixed mesh. The argument uses only
the original quadratic template. The scalar ratio in the face channel
is applied to the whole polarization, followed by a diagonal correction. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

/-- The moving-center criterion before fixing the two shear units.
The argument of L is the physical radius R = 1/a. -/
def MovingScaleLimit (ν : CriticalState) (z : ℝ → NormalizationFactor) (L : ℝ → ℝ × ℝ)
    (K : MixedKernel) : Prop :=
  ∀ (k m : ℕ) (x : Config 2 k) (y : Config 2 m), IsSeparated x y →
    ∀ (A : Fin k → Tensor) (p : ℝ → Fin k → Site) (q : ℝ → Fin m → Site),
      (∀ i, Tendsto (fun a => latticePoint a (p a i)) (𝓝[>] 0) (𝓝 (x i))) →
      (∀ j, Tendsto (fun a => latticePoint a (q a j)) (𝓝[>] 0) (𝓝 (y j))) →
      Tendsto (fun a => latticeMoment ν z (L a⁻¹) a (p a) (q a) A)
        (𝓝[>] 0) (𝓝 (K k m x y A))

/-- Single affine insertion in the two varying shear units. Magnetic
tests may coincide. -/
def SmearedScaleLimit (ν : CriticalState) (z : ℝ → NormalizationFactor) (L : ℝ → ℝ × ℝ)
    (T : StressInsertion) : Prop :=
  ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ H : Point 2 → Tensor, IsTensorTest H →
      Tendsto (fun a => smearedMoment ν z (L a⁻¹) a H f) (𝓝[>] 0) (𝓝 (T.smeared m H f))

/-- Diagonal part of a polarization. -/
def diag (A : Tensor) : Tensor := Matrix.diagonal (fun i => A i i)

theorem diag_test {H : Point 2 → Tensor} (h : IsTensorTest H) :
    IsTensorTest (fun x => diag (H x)) := by
  refine ⟨h.1.comp_left (g := diag) (by ext i j; simp [diag, Matrix.diagonal_apply]), ?_, ?_⟩
  · intro x
    show (diag (H x)).transpose = _
    exact Matrix.diagonal_transpose _
  · intro i j
    by_cases hij : i = j
    · subst j
      simpa only [diag, Matrix.diagonal_apply_eq] using h.2.2 i i
    simp only [diag, Matrix.diagonal_apply_ne _ hij]
    exact contDiff_const

/-- False selects the whole matrix and true selects its diagonal. -/
def part (A : Tensor) (b : Bool) : Tensor := if b then diag A else A

def weight (r ℓ : ℝ × ℝ) (b : Bool) : ℝ :=
  if b then r.1 / ℓ.1 - r.2 / ℓ.2 else r.2 / ℓ.2

variable {r ℓ : ℝ × ℝ} {L : ℝ → ℝ × ℝ}

theorem contract_rescale_ne (hr : r.1 ≠ 0 ∧ r.2 ≠ 0) (ℓ : ℝ × ℝ)
    (σ : SpinConfiguration) (x : Site) (A : Tensor) :
    contract A (latticeTensor ℓ σ x) =
      r.2 / ℓ.2 * contract A (latticeTensor r σ x) +
      (r.1 / ℓ.1 - r.2 / ℓ.2) * contract (diag A) (latticeTensor r σ x) := by
  simp only [contract, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e (a b u v : ℝ) (hu : u ≠ 0) :
      u / v * (a * (b / u)) = a * (b / v) := by
    rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel₀ _ hu, mul_div_assoc]
  by_cases h : i = j
  · subst j
    simp only [diag, Matrix.diagonal_apply_eq, latticeTensor, Matrix.of_apply, ite_true]
    rw [sub_mul, add_sub_cancel, e _ _ _ _ hr.1]
  simp only [diag, Matrix.diagonal_apply_ne _ h, zero_mul, mul_zero, add_zero,
    latticeTensor, Matrix.of_apply, ite_eq_right h]
  exact (e _ _ _ _ hr.2).symm

theorem contract_rescale (hr : 0 < r.1 ∧ 0 < r.2) (ℓ : ℝ × ℝ)
    (σ : SpinConfiguration) (x : Site) (A : Tensor) :
    contract A (latticeTensor ℓ σ x) =
      r.2 / ℓ.2 * contract A (latticeTensor r σ x) +
      (r.1 / ℓ.1 - r.2 / ℓ.2) * contract (diag A) (latticeTensor r σ x) :=
  contract_rescale_ne ⟨hr.1.ne', hr.2.ne'⟩ ℓ σ x A

theorem contract_expansion_ne (hr : r.1 ≠ 0 ∧ r.2 ≠ 0) (ℓ : ℝ × ℝ)
    (σ : SpinConfiguration) (x : Site) (A : Tensor) (a : ℝ) :
    contract A (latticeTensor ℓ σ x) / a ^ 3 =
      ∑ b : Bool, weight r ℓ b * (contract (part A b) (latticeTensor r σ x) / a ^ 3) := by
  rw [contract_rescale_ne hr ℓ, Fintype.sum_bool]
  simp only [weight, part, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem contract_expansion (hr : 0 < r.1 ∧ 0 < r.2) (ℓ : ℝ × ℝ)
    (σ : SpinConfiguration) (x : Site) (A : Tensor) (a : ℝ) :
    contract A (latticeTensor ℓ σ x) / a ^ 3 =
      ∑ b : Bool, weight r ℓ b * (contract (part A b) (latticeTensor r σ x) / a ^ 3) :=
  contract_expansion_ne ⟨hr.1.ne', hr.2.ne'⟩ ℓ σ x A a

theorem lattice_expansion_ne (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (hr : r.1 ≠ 0 ∧ r.2 ≠ 0) (ℓ : ℝ × ℝ) (a : ℝ)
    {k m : ℕ} (p : Fin k → Site) (q : Fin m → Site) (A : Fin k → Tensor) :
    latticeMoment ν z ℓ a p q A =
      ∑ b : Fin k → Bool, (∏ i, weight r ℓ (b i)) *
        latticeMoment ν z r a p q (fun i => part (A i) (b i)) := by
  simp only [latticeMoment, contract_expansion_ne hr ℓ, Fintype.prod_sum (κ := fun _ : Fin k => Bool),
    Finset.prod_mul_distrib, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_assoc _ _ _)
  · intro b _
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    fun_prop

theorem lattice_expansion (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (hr : 0 < r.1 ∧ 0 < r.2) (ℓ : ℝ × ℝ) (a : ℝ)
    {k m : ℕ} (p : Fin k → Site) (q : Fin m → Site) (A : Fin k → Tensor) :
    latticeMoment ν z ℓ a p q A =
      ∑ b : Fin k → Bool, (∏ i, weight r ℓ (b i)) *
        latticeMoment ν z r a p q (fun i => part (A i) (b i)) :=
  lattice_expansion_ne ν z ⟨hr.1.ne', hr.2.ne'⟩ ℓ a p q A

theorem scale_tendsto (h : Tendsto L atTop (𝓝 ℓ)) :
    Tendsto (fun a : ℝ => L a⁻¹) (𝓝[>] 0) (𝓝 ℓ) :=
  h.comp tendsto_inv_nhdsGT_zero

theorem scale_nonzero (hℓ : ℓ.1 ≠ 0 ∧ ℓ.2 ≠ 0) (h : Tendsto L atTop (𝓝 ℓ)) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, (L a⁻¹).1 ≠ 0 ∧ (L a⁻¹).2 ≠ 0 :=
  ((scale_tendsto h).fst_nhds.eventually_ne hℓ.1).and
    ((scale_tendsto h).snd_nhds.eventually_ne hℓ.2)

theorem scale_positive (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (h : Tendsto L atTop (𝓝 ℓ)) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < (L a⁻¹).1 ∧ 0 < (L a⁻¹).2 :=
  ((scale_tendsto h).fst_nhds.eventually_const_lt hℓ.1).and
    ((scale_tendsto h).snd_nhds.eventually_const_lt hℓ.2)

theorem weight_tendsto_ne (hℓ : ℓ.1 ≠ 0 ∧ ℓ.2 ≠ 0) (h : Tendsto L atTop (𝓝 ℓ))
    (b : Bool) :
    Tendsto (fun a : ℝ => weight (L a⁻¹) ℓ b) (𝓝[>] 0) (𝓝 (if b then 0 else 1)) := by
  have h₁ := (scale_tendsto h).fst_nhds.div_const ℓ.1
  have h₂ := (scale_tendsto h).snd_nhds.div_const ℓ.2
  rw [div_self hℓ.1] at h₁
  rw [div_self hℓ.2] at h₂
  cases b
  · exact h₂
  · simpa only [weight, ite_true, sub_self] using h₁.sub h₂

theorem weight_tendsto (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (h : Tendsto L atTop (𝓝 ℓ))
    (b : Bool) :
    Tendsto (fun a : ℝ => weight (L a⁻¹) ℓ b) (𝓝[>] 0) (𝓝 (if b then 0 else 1)) :=
  weight_tendsto_ne ⟨hℓ.1.ne', hℓ.2.ne'⟩ h b

end StressTensor.Unit
end
