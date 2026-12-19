module

public import StressTensor.IsingIII.RadialSpin.Odd.Automatic.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A homogeneous polynomial is determined by its restriction to a small
ball. Transport the local weighted divergence equation by dilation, along
with symmetry and the trace constraint. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Automatic

open Filter QFTInfra.Foundation UniqueCFT UniqueCFT.Radial
open StressTensor.Conservation.Inversion
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

private theorem compress (x : Point 2) : ∃ t : ℝ, 0 < t ∧ radius (t • x) < 1/4 := by
  have hn : 0 ≤ radius x := Real.sqrt_nonneg _
  have hp : 0 < 4 * radius x + 1 := by linarith only [hn]
  refine ⟨_, inv_pos.mpr hp, ?_⟩
  rw [radius_scale (inv_pos.mpr hp), inv_mul_lt_iff₀ hp]
  linarith

/-- A polynomial of degree n + 1 has a divergence of degree n.
The two sides of the cleared conservation equation have degree n + 2. -/
theorem homogeneous_equation {d : ℝ} {f : Components} (g : Components) (n : ℕ)
    (hg : ∀ i j x, DifferentiableAt ℝ (g i j) x)
    (hc : ∀ t : ℝ, ∀ i j x, g i j (t • x) = t ^ (n+1) * g i j x)
    (hc' : ∀ t : ℝ, ∀ j x, divergence g (t • x) j = t ^ n * divergence g x j)
    (he : ∀ i j x, radius x < 1 → f i j x = g i j x)
    (hs : ∀ i j x, f i j x = f j i x) (ht : ∀ x, (∑ i, f i i x) = 0)
    (hd : ∀ {x}, x ≠ 0 → radius x < 1/4 → ∀ j,
      divergence (fun i k z => sqLength z ^ (d - 3) * f i k z) x j = 0) :
    (∀ i j x, g i j x = g j i x) ∧ (∀ x, (∑ i, g i i x) = 0) ∧
    ∀ x j, sqLength x * divergence g x j = (2 * (3 - d)) * ∑ i, x i * g i j x := by
  have hlocal (x : Point 2) {t : ℝ} (h : radius (t • x) < 1/4) (i j : Fin 3) :
      t ^ (n+1) * g i j x = f i j (t • x) := by
    rw [← hc, he i j _ (by linarith only [h])]
  refine ⟨?_, ?_, ?_⟩
  · intro i j x
    obtain ⟨t, hp, hb⟩ := compress x
    apply mul_left_cancel₀ (pow_ne_zero (n+1) hp.ne')
    rw [hlocal x hb, hlocal x hb, hs]
  · intro x
    obtain ⟨t, hp, hb⟩ := compress x
    apply mul_left_cancel₀ (pow_ne_zero (n+1) hp.ne')
    rw [mul_zero, Finset.mul_sum]
    simp only [hlocal x hb, ht]
  intro x j
  by_cases hx : x = 0
  · simp [hx, sqLength]
  obtain ⟨t, hp, hb⟩ := compress x
  have hn := smul_ne_zero hp.ne' hx
  have he' (i : Fin 3) : f i j =ᶠ[𝓝 (t • x)] g i j := by
    have hr : Continuous radius := by unfold radius; fun_prop
    exact ((hr.tendsto _).eventually (gt_mem_nhds (by linarith only [hb] :
      radius (t • x) < 1))).mono (he i j)
  have h := density_equation (g := g) hn j (fun i => hg i j _) he' (hd hn hb j)
  have hsum : (∑ i, (t • x) i * g i j (t • x)) =
      t ^ (n+2) * ∑ i, x i * g i j x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, hc, pow_succ t (n+1)]
    ring
  rw [sqLength_smul, hc', hsum] at h
  apply mul_left_cancel₀ (pow_ne_zero (n+2) hp.ne')
  rw [pow_add] at h ⊢
  convert h using 1 <;> ring

end StressTensor.IsingIII.RadialSpin.Odd.Automatic
end
