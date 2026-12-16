module

public import UniqueCFT.Analysis.Newton
public import UniqueCFT.Field.CoulombContinuation
public import UniqueCFT.Field.FourPointDefinition
public import UniqueCFT.Field.Analytic

/-! Passing from the ordinary four-point kernel to the Wick deficit.
At distinct points each pairing is a fixed multiple of one Newtonian
potential in the first insertion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ContDiff

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel} {x : Config 2 4}

/-- Real analyticity of the deficit at separated insertion points. -/
theorem analyticAt_fourthDeficit (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hx : Function.Injective x) :
    AnalyticAt ℝ (fourthKernelDeficit K) x := by
  have hp (i j : Fin 4) (hij : i ≠ j) :
      AnalyticAt ℝ (fun y : Config 2 4 => K 2 ![y i, y j]) x := by
    let pair : Config 2 4 → Config 2 2 := fun y => ![y i, y j]
    have hc : AnalyticAt ℝ pair x := by
      apply AnalyticAt.pi
      intro k
      fin_cases k
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Point 2) i).analyticAt x
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Point 2) j).analyticAt x
    exact (separated_kernel_analytic (ν := ν) hμ hK 2 (pair x) (injective_pair_of_injective hx hij)).comp hc
  exact ((((hp 0 1 (by decide)).mul (hp 2 3 (by decide))).add
    ((hp 0 2 (by decide)).mul (hp 1 3 (by decide)))).add
    ((hp 0 3 (by decide)).mul (hp 1 2 (by decide)))).sub
      (separated_kernel_analytic (ν := ν) hμ hK 4 x hx)

/-- Twice continuous differentiability on each punctured three-dimensional slice. -/
theorem contDiffAt_fourthDeficit (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hx : Function.Injective x) :
    ContDiffAt ℝ 2 (fun u => fourthKernelDeficit K ![u, x 1, x 2, x 3]) (x 0) :=
  (analyticAt_insert_first (analyticAt_fourthDeficit (ν := ν) hμ hK hx)).contDiffAt

/-- At a Coulomb two-point law the harmonicity of the ordinary kernel
implies harmonicity of the fourth deficit. -/
theorem laplacian3_fourthDeficit_of_kernel {A : ℝ}
    (h₂ : ∀ u v : Point 2, u ≠ v → K 2 ![u, v] = A / radius (u - v))
    (ha : AnalyticAt ℝ (K 4) x) (hx : Function.Injective x)
    (h₄ : laplacian3 (fun u => K 4 ![u, x 1, x 2, x 3]) (x 0) = 0) :
    laplacian3 (fun u => fourthKernelDeficit K ![u, x 1, x 2, x 3]) (x 0) = 0 := by
  let W := fun (i j k : Fin 4) (u : Point 2) =>
    K 2 ![x j, x k] * (A / radius (u - x i))
  have hn₁ := hx.ne (show (0 : Fin 4) ≠ 1 by decide)
  have hn₂ := hx.ne (show (0 : Fin 4) ≠ 2 by decide)
  have hn₃ := hx.ne (show (0 : Fin 4) ≠ 3 by decide)
  have he : (fun u => fourthKernelDeficit K ![u, x 1, x 2, x 3]) =ᶠ[𝓝 (x 0)]
      (fun u => W 1 2 3 u + W 2 1 3 u + W 3 1 2 u - K 4 ![u, x 1, x 2, x 3]) := by
    filter_upwards [continuousAt_id.eventually_ne hn₁, continuousAt_id.eventually_ne hn₂,
      continuousAt_id.eventually_ne hn₃] with u hu hv hw
    change K 2 ![u, x 1] * _ + K 2 ![u, x 2] * _ + K 2 ![u, x 3] * _ - _ = _
    rw [h₂ u _ hu, h₂ u _ hv, h₂ u _ hw]
    simp [W, mul_comm]
  have hW (i j k : Fin 4) (hn : x 0 ≠ x i) :
      ContDiffAt ℝ 2 (W i j k) (x 0) ∧ laplacian3 (W i j k) (x 0) = 0 := by
    have hc := (contDiffAt_newton A hn).of_le (show 2 ≤ (∞ : WithTop ℕ∞) by simp)
    refine ⟨contDiffAt_const.mul hc, ?_⟩
    unfold W
    rw [laplacian3_const_mul _ hc, laplacian3_newton A hn, mul_zero]
  obtain ⟨h₁, l₁⟩ := hW 1 2 3 hn₁
  obtain ⟨h₂', l₂⟩ := hW 2 1 3 hn₂
  obtain ⟨h₃, l₃⟩ := hW 3 1 2 hn₃
  rw [laplacian3_congr he, laplacian3_sub ((h₁.add h₂').add h₃)
    (analyticAt_insert_first ha).contDiffAt, laplacian3_add (h₁.add h₂') h₃,
    laplacian3_add h₁ h₂', l₁, l₂, l₃, h₄]
  simp

end UniqueCFT
end
