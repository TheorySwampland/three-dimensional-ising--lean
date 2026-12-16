module

public import UniqueCFT.Lattice.Report.Arc.ExpRing
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Continuity of the coefficient-algebra exponential along any filter,
using the finite coordinate expansion for products. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null Filter
open scoped Classical Topology

variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {U : Filter ℕ} {u v : ℕ → A} {x y : A}

private theorem product_limit
    (hu : ∀ l : A →ₗ[ℝ] ℝ, Tendsto (fun n => l (u n)) U (𝓝 (l x)))
    (hv : ∀ l : A →ₗ[ℝ] ℝ, Tendsto (fun n => l (v n)) U (𝓝 (l y)))
    (l : A →ₗ[ℝ] ℝ) : Tendsto (fun n => l (u n * v n)) U (𝓝 (l (x*y))) := by
  let e := Module.finBasis ℝ A
  let L := fun i => l.comp (LinearMap.mulLeft ℝ (e i))
  have he (x y : A) : l (x*y) = ∑ i, e.coord i x * L i y := by
    conv_lhs => rw [←e.sum_repr x]
    rw [Finset.sum_mul,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc,map_smul]; rfl
  simp only [he]
  exact tendsto_finsetSum _ fun i _ => (hu (e.coord i)).mul (hv (L i))

private theorem power_limit
    (hu : ∀ l : A →ₗ[ℝ] ℝ, Tendsto (fun n => l (u n)) U (𝓝 (l x)))
    (k : ℕ) (l : A →ₗ[ℝ] ℝ) : Tendsto (fun n => l ((u n)^k)) U (𝓝 (l (x^k))) := by
  induction k generalizing l with
  | zero => simp only [pow_zero]; exact tendsto_const_nhds
  | succ k ih =>
    simp only [pow_succ]
    exact product_limit (u := fun n => (u n)^k) ih hu l

theorem expRing_limit (b : Base A)
    (hu : ∀ l : A →ₗ[ℝ] ℝ, Tendsto (fun n => l (u n)) U (𝓝 (l x)))
    (l : A →ₗ[ℝ] ℝ) : Tendsto (fun n => l (expRing b (u n))) U (𝓝 (l (expRing b x))) := by
  have hr : Tendsto (fun n => b.residue (u n)) U (𝓝 (b.residue x)) :=
    hu b.residue.toLinearMap
  let z (x : A) := x - algebraMap ℝ A (b.residue x)
  have hz (m : A →ₗ[ℝ] ℝ) : Tendsto (fun n => m (z (u n))) U (𝓝 (m (z x))) := by
    simp only [z,map_sub,Algebra.algebraMap_eq_smul_one,map_smul,smul_eq_mul]
    exact (hu m).sub (hr.mul_const _)
  simp only [expRing,finiteExp,map_sum,map_smul,smul_eq_mul]
  exact (Real.continuous_exp.continuousAt.tendsto.comp hr).mul
    (tendsto_finsetSum _ fun i _ => (power_limit (u := z ∘ u) hz i l).const_mul _)

end UniqueCFT.Report.Arc
end
