module

public import UniqueCFT.Conformal.Probe.Change
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Determinant

/-! The spatial motion of n independent insertion points has Jacobian
cost at most the n-th power of the cost for one point. A common
translation of the configuration leaves this bound unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory MeasureTheory.Measure Set ContinuousLinearMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  {r J : ℝ}

theorem Motion.of_det {μ : Measure X} [IsAddHaarMeasure μ]
    {G L : Set X} {α : X → ℝ → X} {A : ℝ → X → X →L[ℝ] X}
    (hG : MeasurableSet G) (ma : Measurable (fun p : X × ℝ => α p.1 p.2))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun x => α x t) G)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ G, HasFDerivAt (fun y => α y t) (A t x) x)
    (hJ : 0 ≤ J) (hj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ G, 1 ≤ J * |(A t x).det|)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : X, ‖z‖ < r → MapsTo (fun x => α x t - z) G L) :
    Motion μ G L α r J := by
  refine ⟨ma, fun t ht z hz => ?_⟩
  apply Pullback.of_det (g' := A t) hG _ _ _ (hm t ht z hz) hJ (hj t ht)
  · exact (ma.comp (measurable_id'.prodMk measurable_const)).sub measurable_const
  · exact fun _ hx _ hy hxy => hi t ht hx hy (by simpa only [sub_left_inj] using hxy)
  · exact fun x hx => ((hd t ht x hx).sub_const z).hasFDerivWithinAt

/-- Pointwise action of a path of maps on a configuration. -/
def positions {n : ℕ} (g : X → ℝ → X) (x : Fin n → X) (t : ℝ) (i : Fin n) : X :=
  g (x i) t

omit [MeasurableSpace X] [BorelSpace X] in
theorem det_coordinates {n : ℕ} (A : Fin n → X →L[ℝ] X) :
    (ContinuousLinearMap.piMap A).det = ∏ i, (A i).det := by
  exact LinearMap.det_pi (fun i => (A i).toLinearMap)

/-- A one-point determinant bound suffices for the whole configuration.
In particular the loss is exponential in n rather than factorial. -/
theorem Motion.coordinates {n : ℕ} {μ : Measure (Fin n → X)} [IsAddHaarMeasure μ]
    {G L : Set (Fin n → X)} {U : Set X} {g : X → ℝ → X}
    {A : ℝ → X → X →L[ℝ] X}
    (hG : MeasurableSet G) (hU : ∀ x ∈ G, ∀ i, x i ∈ U)
    (mg : Measurable (fun p : X × ℝ => g p.1 p.2))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun x => g x t) U)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, HasFDerivAt (fun y => g y t) (A t x) x)
    (hJ : 0 ≤ J) (hj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, 1 ≤ J * |(A t x).det|)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : Fin n → X, ‖z‖ < r →
      MapsTo (fun x => positions g x t - z) G L) :
    Motion μ G L (positions g) r (J ^ n) := by
  let D (t : ℝ) (x : Fin n → X) := ContinuousLinearMap.piMap (fun i => A t (x i))
  refine Motion.of_det (A := D) hG ?_ ?_ ?_ (pow_nonneg hJ _) ?_ hm
  · refine Measurable.of_eval (fun i => ?_)
    have hm' : Measurable (fun p : (Fin n → X) × ℝ => (p.1 i, p.2)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    exact mg.comp hm'
  · intro t ht x hx y hy hxy
    exact funext fun i => hi t ht (hU x hx i) (hU y hy i) (congrFun hxy i)
  · intro t ht x hx
    exact hasFDerivAt_pi.mpr fun i =>
      (hd t ht _ (hU x hx i)).comp x (f := fun y : Fin n → X => y i)
        (hasFDerivAt_apply i x)
  · intro t ht x hx
    rw [show (D t x).det = _ from det_coordinates (fun i => A t (x i)), Finset.abs_prod]
    have h := Finset.one_le_prod₀ (s := Finset.univ)
      (fun i _ => hj t ht _ (hU x hx i))
    simpa only [Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] using h

end UniqueCFT.Probe
end
