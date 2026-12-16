module

public import UniqueCFT.Field.CoulombPair
public import UniqueCFT.Field.CoulombStencil
public import UniqueCFT.Field.ReflectionMixed
public import UniqueCFT.Analysis.SecondDifferenceLaplacian

/-! Reflection positivity against any ordered or unordered triple.
The test point is on the negative side, so the reflected two-point kernel
is a smooth function in a full neighborhood of the diagonal of test points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ContDiff

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel} {A : ℝ}

/-- The Newtonian pairing between negative times and their positive reflections. -/
def reflectedNewton (A : ℝ) (u v : Point 2) : ℝ :=
  A / radius (u - timeReflection 2 v)

private theorem reflected_ne {u v : Point 2} (hu : u 0 < 0) (hv : v 0 < 0) :
    u ≠ timeReflection 2 v := by
  intro he
  have hp : 0 < timeReflection 2 v 0 := by simpa [timeReflection] using hv
  exact (ne_of_lt (hu.trans hp)) (congrFun he 0)

private theorem reflect_twice (z : Point 2) : timeReflection 2 (timeReflection 2 z) = z := by
  funext i
  by_cases h : i = 0 <;> simp [timeReflection, h]

private theorem negative_nhds {x : Point 2} (hx : x 0 < 0) :
    {u : Point 2 | u 0 < 0} ∈ 𝓝 x :=
  ((continuous_apply 0).continuousAt).eventually (gt_mem_nhds hx)

/-- Smoothness of the two-variable reflected kernel near any strictly
negative insertion, including on its ordinary diagonal. -/
theorem contDiffAt_reflectedNewton (A : ℝ) {x : Point 2} (hx : x 0 < 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (reflectedNewton A)) (x, x) := by
  let d : Point 2 × Point 2 → Point 2 := fun z => z.1 - timeReflection 2 z.2
  have hc : ContDiff ℝ ∞ d := by
    apply ContDiff.sub contDiff_fst
    apply contDiff_pi.mpr
    intro i
    by_cases hi : i = 0
    · simp only [timeReflection, hi, ↓reduceIte]
      fun_prop
    · simp only [timeReflection, hi, ↓reduceIte]
      fun_prop
  have hn : d (x, x) ≠ 0 := sub_ne_zero.mpr (reflected_ne hx hx)
  change ContDiffAt ℝ ∞ (fun p : Point 2 × Point 2 => A / radius (d p)) (x, x)
  simpa only [Function.comp_def, sub_zero] using
    (contDiffAt_newton A hn).comp (x, x) hc.contDiffAt

/-- For every nearby reflected point the pole lies strictly across the plane. -/
theorem eventually_laplacian3_reflectedNewton (A : ℝ) {x : Point 2} (hx : x 0 < 0) :
    ∀ᶠ v in 𝓝 x, laplacian3 (fun u => reflectedNewton A u v) x = 0 := by
  filter_upwards [negative_nhds hx] with v hv
  exact laplacian3_newton A (reflected_ne hx hv)

private theorem reflected_pair_eq (h₂ : ∀ u v : Point 2, u ≠ v → K 2 ![u, v] = A / radius (u - v))
    {n : ℕ} (u : Fin n → Point 2) (hu : ∀ i, u i 0 < 0) (i j : Fin n) :
    K 2 ![u i, timeReflection 2 (u j)] = reflectedNewton A (u i) (u j) :=
  h₂ _ _ (reflected_ne (hu i) (hu j))

/-- Apply the one-three reflection Cauchy bound to a second-difference stencil.
The constant is the same six-point value for every step length. -/
theorem eventually_fourth_diffLaplacian_sq_le
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (h₂ : ∀ u v : Point 2, u ≠ v → K 2 ![u, v] = A / radius (u - v))
    {x : Point 2} (hx : x 0 < 0) {y : Fin 3 → Point 2} (hy : ∀ j, 0 < y j 0)
    (hi : Function.Injective y) :
    ∀ᶠ h : ℝ in 𝓝 0,
      diffLaplacian h (fun u => K 4 ![u, y 0, y 1, y 2]) x ^ 2 ≤
      diffLaplacian h (fun u => diffLaplacian h (reflectedNewton A u) x) x *
        K 6 ![timeReflection 2 (y 0), timeReflection 2 (y 1), timeReflection 2 (y 2),
          y 0, y 1, y 2] := by
  apply eventually_diffLaplacian_sq_le (negative_nhds hx)
  intro n u w hu
  have hpos (i : Fin n) : 0 < timeReflection 2 (u i) 0 := by
    simpa [timeReflection] using (show u i 0 < 0 from hu i)
  simpa only [reflect_twice, reflected_pair_eq h₂ u hu] using
    reflected_one_three_sq_le (ν := ν) hμ hK (fun i => timeReflection 2 (u i)) w y hpos hy hi

/-- If the reflected Newtonian norm of the Laplacian stencil tends to zero,
the first insertion is harmonic on the opposite side from the triple. -/
theorem laplacian3_fourth_on_negative_side_of_tendsto
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (h₂ : ∀ u v : Point 2, u ≠ v → K 2 ![u, v] = A / radius (u - v))
    {x : Config 2 4} (hi : Function.Injective x) (hx : x 0 0 < 0)
    (hy : ∀ j : Fin 3, 0 < x j.succ 0)
    (ht : Tendsto (fun h => diffLaplacian h
      (fun u => diffLaplacian h (reflectedNewton A u) (x 0)) (x 0)) (𝓝[>] 0) (𝓝 0)) :
    laplacian3 (fun u => K 4 ![u, x 1, x 2, x 3]) (x 0) = 0 := by
  have ha := analyticAt_insert_first (separated_kernel_analytic (ν := ν) hμ hK 4 x hi)
  have hd := tendsto_diffLaplacian ha.contDiffAt
  have hb := eventually_fourth_diffLaplacian_sq_le (ν := ν) hμ hK h₂ hx (y := x ∘ Fin.succ)
    hy (hi.comp (Fin.succ_injective 3))
  have hl := le_of_tendsto_of_tendsto (hd.pow 2) (ht.mul_const _)
    (hb.filter_mono nhdsWithin_le_nhds)
  rw [zero_mul] at hl
  exact sq_eq_zero_iff.mp (le_antisymm hl (sq_nonneg _))

end UniqueCFT
end
