module

public import StressTensor.IsingIII.RadialSpin.Odd.Partition.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Balance.Main
public import UniqueCFT.Conformal.Radial.ProductRadius
import Mathlib.Tactic.Linarith

/-! Removing one point from a bounded magnetic product. Its complement
is a single exterior vector, independent of the new position assigned
to the removed point and of the conserved current used to test it. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII.RadialSpin
open StressTensor.IsingIII.RadialSpin.Odd (insertAt)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {χ : RealTest} {u : Space μ}
    {k : ℕ} {y : Config 2 k} {R s : ℝ}

/-- The same exterior representative realizes every one-point variation
and factors the original product against any bounded reading. -/
theorem magnetic_complement (hu : Mode hcf.1 Δ u) (hs : 0 < s)
    (hsep : ∀ i j, i ≠ j → R + s ≤ radius (y i - y j)) (i : Fin k) :
    ∃ H : Ambient μ, H ∈ localSpace μ (outsideAt (y i) R) ∧
      (∀ x : Point 2, ⟪insertAt hμ hcf.1 Δ u x s, H⟫ =
        ∫ ω, ∏ j, insertAt hμ hcf.1 Δ u ((Function.update y i x) j) s ω ∂μ.toMeasure) ∧
      ∀ U : Ambient μ, Bounded U →
        Odd.bind U (Odd.Density.magneticProduct hμ hcf.1 u hu y s)
          (Lp.const 2 μ.toMeasure (1 : ℝ)) =
        Odd.bind U (insertAt hμ hcf.1 Δ u (y i) s) H := by
  let f (j : Fin k) := insertAt hμ hcf.1 Δ u (y j) s
  obtain ⟨H, hH, hl⟩ := bounded_product (μ := μ) (Finset.univ.erase i) f
    (fun j => Odd.insert_bounded hμ hcf.1 hu (y j) s)
  refine ⟨H, hl _ ?_, ?_, ?_⟩
  · intro j hj
    exact localSpace_mono μ (separated_ball (hsep i j (Finset.ne_of_mem_erase hj).symm))
      (Odd.insert_inside hμ hcf.1 Δ u (y j) hs)
  · intro x
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hH] with ω he
    rw [Real.inner_apply, he, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Function.update_self]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  intro U hU
  rw [Odd.bind_integral hU, Odd.bind_integral hU]
  apply integral_congr_ae
  filter_upwards [hH, Odd.Density.magneticProduct_ae hμ hcf.1 hu y s,
    Lp.coeFn_const 2 μ.toMeasure (1 : ℝ)] with ω he hp h₁
  rw [he, hp, h₁, Function.const_apply, mul_one, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    mul_assoc]
  rfl

/-- The exterior representative chosen for the moving point also works
for all current components and all compact flux cutoffs. -/
theorem magnetic_decomposition (hu : Mode hcf.1 Δ u) (hs : 0 < s)
    (hsep : ∀ i j, i ≠ j → R + s ≤ radius (y i - y j)) :
    ∃ H : Fin k → Ambient μ, (∀ i, H i ∈ localSpace μ (outsideAt (y i) R)) ∧
      (∀ i, ∀ x : Point 2, ⟪insertAt hμ hcf.1 Δ u x s, H i⟫ =
        ∫ ω, ∏ j, insertAt hμ hcf.1 Δ u ((Function.update y i x) j) s ω ∂μ.toMeasure) ∧
      ∀ ⦃d : ℝ⦄ ⦃J : Odd.Field μ⦄, Odd.Conserved hμ hcf.1 d J →
        ∀ (i : Fin k) (f : RealTest) (j : Fin 3),
          Odd.moment hμ hcf.1 d J s f (Odd.Density.magneticProduct hμ hcf.1 u hu y s)
            (Lp.const 2 μ.toMeasure (1 : ℝ)) (fun _ => 1) j =
          Odd.moment hμ hcf.1 d J s f (insertAt hμ hcf.1 Δ u (y i) s) (H i)
            (fun _ => 1) j := by
  choose H hH hp hb using magnetic_complement hμ hcf hu hs hsep
  refine ⟨H, hH, hp, ?_⟩
  intro d J hJ i f j
  unfold Odd.moment
  refine Finset.sum_congr rfl fun l _ => integral_congr_ae (.of_forall fun x => ?_)
  exact congrArg (· * _) (hb i _ (Odd.insert_bounded hμ hcf.1 (hJ.mode l j) x s))

end StressTensor.IsingIII.EvenCurrent
end
