module

public import StressTensor.Charge.Window.Flux
public import StressTensor.Charge.Window.Strain

/-! The innermost magnetic window sees precisely the generator of
dilations. The magnetic window about e is outside the velocity support. -/

@[expose] public section
noncomputable section
namespace StressTensor.Charge.Window

open QFTInfra.Foundation Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {f : Point 2 → ℝ} {χ : ℝ → ℝ} {t : ℝ} {v : Fin 3 → RealTest} {a b : RealTest}

theorem divergence_local (hv : ∀ i x, v i x = x i * cutoff χ t x)
    {x : Point 2} {c : ℝ} (h : cutoff χ t =ᶠ[𝓝 x] fun _ => c) :
    divergence v x = 3 * c := by
  have hp (i : Fin 3) : partialTest i (v i) x = c := by
    have he : (v i : Point 2 → ℝ) =ᶠ[𝓝 x] fun y => y i * c :=
      h.mono fun y hy => by rw [hv, hy]
    rw [Ward.partial_apply, he.fderiv_eq, ((hasFDerivAt_apply (𝕜 := ℝ) i x).mul_const c).fderiv]
    simp
  rw [divergence, sum_apply]
  simp [hp]

theorem ward_apply (Δ : ℝ) (v : Fin 3 → RealTest) (a : RealTest) (x : Point 2) :
    wardTest Δ v a x =
      -(∑ i, fderiv ℝ (fun y => v i y * a y) x (Pi.single i 1)) +
        Δ / 3 * (divergence v x * a x) := by
  have hm (u : RealTest) : (SchwartzMap.smulLeftCLM ℝ u a : Point 2 → ℝ) =
      fun y => u y * a y := by
    funext y
    rw [SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth, smul_eq_mul]
  change -divergence (fun i => SchwartzMap.smulLeftCLM ℝ (v i) a) x +
    Δ / 3 * (SchwartzMap.smulLeftCLM ℝ (divergence v) a x) = _
  rw [hm (divergence v)]
  congr 2
  rw [divergence, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Ward.partial_apply, hm]

theorem ward_near (Δ : ℝ) (hi : ∀ r : ℝ, |r| ≤ 1 → χ r = 1)
    (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1) (ht : 0 < t) (ht' : t < 1 / 4)
    (hv : ∀ i x, v i x = x i * cutoff χ t x)
    (ha : ∀ x, a (t ^ 2 • x) = f x) (x : Point 2) :
    wardTest Δ v a (t ^ 2 • x) = response Δ f x := by
  have he (i : Fin 3) (y : Point 2) :
      v i (t ^ 2 • y) * a (t ^ 2 • y) = t ^ 2 * (y i * f y) := by
    rw [ha, hv]
    by_cases hy : f y = 0
    · rw [hy, mul_zero, mul_zero, mul_zero]
    rw [(near_cutoff hi ht ht' y (hf y hy)).eq_of_nhds, Pi.smul_apply, smul_eq_mul, mul_one,
      mul_assoc]
  have hd (i : Fin 3) :
      fderiv ℝ (fun y => v i y * a y) (t ^ 2 • x) (Pi.single i 1) = flux f i x := by
    rw [fderiv_dilate (g := fun y => v i y * a y) (h := fun y => y i * f y)
      (pow_pos ht 2) (he i)]
    rfl
  rw [ward_apply, ha]
  simp only [hd, response]
  by_cases hx : f x = 0
  · rw [hx, mul_zero, mul_zero, mul_zero]
  rw [divergence_local hv (near_cutoff hi ht ht' x (hf x hx))]
  ring

theorem ward_far (Δ : ℝ) (ho : ∀ r : ℝ, 4 ≤ |r| → χ r = 0)
    (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1) (ht : 0 < t) (ht' : t < 1 / 4)
    (hv : ∀ i x, v i x = x i * cutoff χ t x)
    (hb : ∀ x, b (e + t ^ 2 • x) = f x) : wardTest Δ v b = 0 := by
  have hc (y : Point 2) (hy : b y ≠ 0) : cutoff χ t =ᶠ[𝓝 y] fun _ => 0 := by
    let x := (t ^ 2)⁻¹ • (y - e)
    have hx : e + t ^ 2 • x = y := by simp [x, smul_inv_smul₀ (pow_ne_zero 2 ht.ne')]
    have hn : f x ≠ 0 := by rwa [← hb x, hx]
    simpa only [hx] using far_cutoff ho ht ht' x (hf x hn)
  have hz (i : Fin 3) : (fun y => v i y * b y) = fun _ => (0 : ℝ) := by
    funext y
    rw [hv]
    by_cases hy : b y = 0
    · rw [hy, mul_zero]
    rw [(hc y hy).eq_of_nhds, mul_zero, zero_mul]
  ext x
  rw [ward_apply]
  have hd : divergence v x * b x = 0 := by
    by_cases hx : b x = 0
    · rw [hx, mul_zero]
    rw [divergence_local hv (hc x hx), mul_zero, zero_mul]
  simp [hz, hd]

end StressTensor.Charge.Window
end
