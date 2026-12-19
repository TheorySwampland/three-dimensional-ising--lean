module

public import StressTensor.IsingIII.WardCharge.Surface.Region
public import StressTensor.IsingIII.WardCharge.Surface.Current
import StressTensor.IsingIII.WardCharge.Conformal.Integral
import StressTensor.IsingIII.WardCharge.Conformal.Cutoff
import StressTensor.Ward.Test
import StressTensor.Conservation.Isolate
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! A compact localization of the current for the Gauss–Green identity.
Agreeing cutoffs remove every insertion from the support of the vector
field, so smoothness is needed only at separated points. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

variable {k m : ℕ} {K : MixedKernel} {x : Config 2 k} {y : Config 2 m} {u : Point 2} {χ ψ : RealTest}

def localized (K : MixedKernel) (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (g : Generator) (χ ψ : RealTest) (u : Point 2) : Point 2 :=
  (ψ u - χ u) • current K x y A g u

theorem localized_compact (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (g : Generator) (hχ : HasCompactSupport (χ : Point 2 → ℝ))
    (hψ : HasCompactSupport (ψ : Point 2 → ℝ)) :
    HasCompactSupport (localized K x y A g χ ψ) :=
  (hψ.sub hχ).smul_right

theorem localized_dot (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (g : Generator) (χ ψ : RealTest) (u n : Point 2) :
    localized K x y A g χ ψ u ⬝ᵥ n = (ψ u - χ u) * flux K x y A g u n := by
  rw [localized, smul_dotProduct, current_dot, smul_eq_mul]

private theorem agree_at_collision (hs : IsSeparated x y)
    (hx : ∀ i, (ψ : Point 2 → ℝ) =ᶠ[𝓝 (x i)] (χ : Point 2 → ℝ))
    (hy : ∀ j, (ψ : Point 2 → ℝ) =ᶠ[𝓝 (y j)] (χ : Point 2 → ℝ))
    (hn : ¬ IsSeparated (Fin.cons u x) y) :
    (ψ : Point 2 → ℝ) =ᶠ[𝓝 u] (χ : Point 2 → ℝ) := by
  by_contra h
  exact hn (Conservation.head_separated_iff.mpr
    ⟨hs, fun i hi => h (hi ▸ hx i), fun j hj => h (hj ▸ hy j)⟩)

private theorem localized_zero (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (g : Generator)
    (he : (ψ : Point 2 → ℝ) =ᶠ[𝓝 u] (χ : Point 2 → ℝ)) :
    localized K x y A g χ ψ =ᶠ[𝓝 u] fun _ => 0 := by
  filter_upwards [he] with z hz
  rw [localized, hz, sub_self, zero_smul]

/-- The localized current extends across all background points as a
globally continuously differentiable field. -/
theorem localized_smooth (hK : IsSmoothOffDiagonal K) (hs : IsSeparated x y)
    (hx : ∀ i, (ψ : Point 2 → ℝ) =ᶠ[𝓝 (x i)] (χ : Point 2 → ℝ))
    (hy : ∀ j, (ψ : Point 2 → ℝ) =ᶠ[𝓝 (y j)] (χ : Point 2 → ℝ))
    (A : Fin k → Tensor) (g : Generator) :
    ContDiff ℝ 1 (localized K x y A g χ ψ) := by
  refine contDiff_iff_contDiffAt.mpr fun u => ?_
  by_cases hu : IsSeparated (Fin.cons u x) y
  · exact ((ψ.smooth 1).sub (χ.smooth 1)).contDiffAt.smul (current_smooth hK hu A g)
  exact contDiffAt_const.congr_of_eventuallyEq
    (localized_zero K x y A g (agree_at_collision hs hx hy hu))

private theorem localized_div_separated (hK : IsSmoothOffDiagonal K)
    (ht : IsSymmetricTraceless K) (hd : IsConserved K)
    (hs : IsSeparated (Fin.cons u x) y) (A : Fin k → Tensor) (g : Generator)
    (hu : (ψ : Point 2 → ℝ) =ᶠ[𝓝 u] fun _ => 1) :
    divField (localized K x y A g χ ψ) u = -integrand K x y A g χ u := by
  have hv (i : Fin 3) : DifferentiableAt ℝ (fun z => current K x y A g z i) u :=
    (contDiffAt_pi.mp (current_smooth hK hs A g) i).differentiableAt one_ne_zero
  have he (i : Fin 3) :
      fderiv ℝ (fun z => localized K x y A g χ ψ z i) u (Pi.single i 1) =
        (ψ u - χ u) * fderiv ℝ (fun z => current K x y A g z i) u (Pi.single i 1) -
          current K x y A g u i * partialTest i χ u := by
    change fderiv ℝ (fun z => (ψ z - χ z) * current K x y A g z i) u (Pi.single i 1) = _
    rw [fderiv_fun_mul ((ψ.differentiable u).fun_sub (χ.differentiable u)) (hv i),
      fderiv_fun_sub (ψ.differentiable u) (χ.differentiable u), hu.fderiv_eq, Ward.partial_apply]
    simp [sub_eq_add_neg]
  simp only [divField, he, Finset.sum_sub_distrib, ← Finset.mul_sum,
    current_conserved hK ht hd hs A g, mul_zero, zero_sub]
  exact congrArg Neg.neg (current_dot K x y A g u (fun i => partialTest i χ u))

/-- Where the outer cutoff equals one, divergence gives the negative
of the original charge integrand. This includes every collision in the
region since both sides then vanish in a neighborhood. -/
theorem localized_div (hK : IsSmoothOffDiagonal K)
    (ht : IsSymmetricTraceless K) (hd : IsConserved K) (hs : IsSeparated x y)
    (hx : ∀ i, (ψ : Point 2 → ℝ) =ᶠ[𝓝 (x i)] (χ : Point 2 → ℝ))
    (hy : ∀ j, (ψ : Point 2 → ℝ) =ᶠ[𝓝 (y j)] (χ : Point 2 → ℝ))
    (A : Fin k → Tensor) (g : Generator)
    (hu : (ψ : Point 2 → ℝ) =ᶠ[𝓝 u] fun _ => 1) :
    divField (localized K x y A g χ ψ) u = -integrand K x y A g χ u := by
  by_cases h : IsSeparated (Fin.cons u x) y
  · exact localized_div_separated hK ht hd h A g hu
  have he := agree_at_collision hs hx hy h
  have hz (i : Fin 3) : (fun z => localized K x y A g χ ψ z i) =ᶠ[𝓝 u] fun _ => 0 :=
    (localized_zero K x y A g he).mono fun _ h₀ => congrFun h₀ i
  rw [Conformal.integrand_zero _ _ _ _ (Conformal.outside_window g (he.symm.trans hu))]
  simp [divField, fun i => (hz i).fderiv_eq (𝕜 := ℝ)]

end StressTensor.IsingIII.WardCharge.Surface
end
