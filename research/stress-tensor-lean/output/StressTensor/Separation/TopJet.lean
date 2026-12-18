module

public import StressTensor.Separation.Direction
public import StressTensor.Separation.Exchange
public import StressTensor.Separation.PowerJet
import Mathlib.Tactic.Linarith

/-! The highest angular frequency of the Taylor term of degree m.
A positive spectral level misses the diagonal coefficient but contributes
an explicit generalized binomial coefficient in the second expansion. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter Unitarity
open scoped Topology

def ray (f : ℂ → ℂ) (θ : ℝ) (r : ℝ) := f ((r : ℂ) * wave 1 θ)

def topJet (m : ℕ) (f : ℂ → ℂ) := extract m (fun θ => jet m (ray f θ))

theorem ray_smooth {n : ℕ} {f : ℂ → ℂ} (hf : ContDiffAt ℝ n f 0) (θ : ℝ) :
    ContDiffAt ℝ n (ray f θ) 0 := by
  have h : ContDiffAt ℝ n (fun t : ℝ => (t : ℂ) * wave 1 θ) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const
  exact (show ContDiffAt ℝ n f (((0:ℝ) : ℂ) * wave 1 θ) by simpa using hf).comp 0 h

theorem topJet_radial {n : ℕ} {f : ℂ → ℂ} (hf : ContDiffAt ℝ n f 0) :
    topJet n f = extract n (fun θ => radialCoefficient n (ray f θ)) := by
  simp_rw [radial_taylor (ray_smooth hf _)]
  rfl

theorem topJet_congr {m : ℕ} {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) : topJet m f = topJet m g := by
  have h' (t : ℝ) : ray f t =ᶠ[𝓝 0] ray g t := by
    have he : Tendsto (fun r : ℝ => (r : ℂ) * wave 1 t) (𝓝 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mul_const (wave 1 t)
    exact he.eventually h
  simp only [topJet, jet, (h' _).iteratedDeriv_eq m]

theorem extract_add (m : ℤ) (f g : ℝ → ℂ) :
    extract m (fun t => f t + g t) = extract m f + extract m g := map_add _ _ _

theorem frequencies_wave {q : ℝ} {k : ℤ} (hk : k ∈ band q) : Frequencies q (wave k) := by
  refine ⟨fun i => if i = k then 1 else 0, fun t => ?_⟩
  simp [ite_mul,hk]

theorem positive_diagonal {n : ℕ} {q : ℝ} {k : ℤ} {f : ℂ → ℂ}
    (hk : k ∈ band q) (hf : ContDiffAt ℝ n f 0) :
    extract n (fun θ => radialCoefficient n
      (fun r => power q r * (wave k θ * ray f θ r))) = 0 := by
  have hq := (abs_nonneg (k : ℝ)).trans (mem_band.mp hk).le
  simp_rw [mul_left_comm (power q _) (wave k _), radial_const_mul _ (wave k _),
    radial_taylor_power (ray_smooth hf _) hq, Finset.mul_sum]
  rw [extract_sum _ _ (fun (j : ℕ) θ => wave k θ *
    (if q + (j : ℝ) = n then jet j (ray f θ) else 0))]
  refine Finset.sum_eq_zero fun j hj => ?_
  by_cases he : q + j = n
  · simp only [he,ite_true]
    have hl : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    apply (frequencies_wave hk).extract_product j (directional_frequencies
      (hf.of_le (by exact_mod_cast hl)))
    simpa using he.le
  simp [he, show (fun _ : ℝ => (0 : ℂ)) = 0 from rfl]

theorem topJet_polar (s : ℝ) (k : ℤ) (m : ℕ) :
    topJet m (fun z => angularPower s k (1 + z)) = coeff ((s+k)/2) m := by
  unfold topJet ray jet
  simp only [div_eq_mul_inv (iteratedDeriv _ _ _)]
  rw [extract_mul_const, angularPower_extract]
  have hn : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [mul_right_comm, mul_inv_cancel₀ hn, one_mul]

/-- The two projections may be performed in either order, once every
fixed-radius term is a genuine Taylor coefficient of degree m. -/
theorem topJet_exchange {m : ℕ} {F : ℝ → ℂ → ℂ} (a : ℝ → ℂ)
    (hf : ∀ᶠ r in 𝓝[>] (0:ℝ), ContDiffAt ℝ m (F r) 0) (n : ℝ) :
    radialCoefficient n (fun r => a r * topJet m (F r)) =
      extract m (fun θ => radialCoefficient n (fun r => a r * jet m (ray (F r) θ))) := by
  rw [extract_radial (d := m + 1) (f := fun r θ => a r * jet m (ray (F r) θ))
    (hf.mono fun r hr => (directional_frequencies hr).smul (a r))]
  simp only [extract_const_mul, topJet]

end StressTensor.Separation
end
