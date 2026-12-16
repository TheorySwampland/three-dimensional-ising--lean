module

public import UniqueCFT.Analysis.Modular.Analytic.Core
public import UniqueCFT.Analysis.Modular.ComplexCalculus
public import UniqueCFT.Analysis.Modular.Gaussian.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The midpoint of the complex Gaussian family gives the reflected
vacuum vector. Multiplication by the modulus removes the square-root
ratio without ever inverting an unbounded operator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

/-- Midpoint identity on the entire compact spectral interval. -/
theorem wave_half_mul {s : ℝ} (hs : s ∈ Axis) :
    (Real.sqrt (s * (1 - s)) : ℂ) * wave (1/2) s = ((1 - s) * zeroWave s : ℝ) := by
  rcases hs.1.eq_or_lt with he | hp
  · simp [← he, zeroWave]
  rcases hs.2.eq_or_lt with he | hq
  · simp [he]
  have ht : 0 < 1 - s := sub_pos.mpr hq
  have he : Real.exp (logRatio s) = (1 - s) / s := Real.exp_log (by positivity)
  have hsqrt : Real.sqrt (s * (1 - s)) * Real.exp (logRatio s / 2) = 1 - s := by
    apply (sq_eq_sq₀ (by positivity) ht.le).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add, add_halves, he]
    field_simp
  have hφ : wave (1/2) s = (zeroWave s * Real.exp (logRatio s / 2) : ℝ) := by
    rw [wave, Contour.phi, zeroWave, mul_assoc, ← Real.exp_add]
    push_cast
    congr 2
    ring
  rw [hφ, ← Complex.ofReal_mul, mul_left_comm, hsqrt, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem modulus_injective (S : StandardSubspace E) : Function.Injective (modulus S) :=
  cfc_injective_of_interior S (by fun_prop) (fun _ hs ht =>
    (Real.sqrt_pos.mpr (mul_pos hs (sub_pos.mpr ht))).ne')

theorem modulus_mul_half (S : StandardSubspace E) :
    modulus S * lift S (waveMap (1/2)) = (1 - transform S) * zeroOperator S := by
  let f : C(Axis, ℂ) := ⟨fun s => (Real.sqrt (s.val * (1 - s.val)) : ℂ), by fun_prop⟩
  have hf : lift S f = modulus S :=
    lift_real S (by fun_prop) (fun _ => rfl)
  have hg : lift S (f * waveMap (1/2)) =
      cfc (fun s : ℝ => (1 - s) * zeroWave s) (transform S) :=
    lift_real S (by fun_prop) (fun s => wave_half_mul s.property)
  rw [map_mul, hf, cfc_mul (fun s => 1 - s) zeroWave _ (by fun_prop)
    continuous_zeroWave.continuousOn] at hg
  have hc : cfc (fun s : ℝ => 1 - s) (transform S) = 1 - transform S := by
    change cfc (fun s => (1 : ℝ → ℝ) s - id s) (transform S) = _
    rw [cfc_sub (1 : ℝ → ℝ) id, cfc_one ℝ _ (transform_selfAdjoint S),
      cfc_id ℝ _ (transform_selfAdjoint S)]
  rw [hc] at hg
  exact hg

/-- The half-translate of a smoothed real vector is its modular conjugate. -/
theorem polar_zeroOperator {S : StandardSubspace E} {x : E} (hx : x ∈ S.toClosedSubmodule) :
    polar S (zeroOperator S x) = lift S (waveMap (1/2)) x := by
  apply modulus_injective S
  rw [← flip_polar, polar_twice, ← mul_apply_eq_comp, modulus_mul_half, mul_apply_eq_comp,
    sub_apply, one_apply_eq_self, (Graph.fixed (zeroOperator_mem S hx)).equation]

end UniqueCFT.Modular
end
