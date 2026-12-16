module

public import UniqueCFT.Lattice.Strip.Window.Commutation
public import UniqueCFT.Lattice.Strip.Window.Generator

/-!
# Comparing finite resampling charts

The scalar action of an update depends only on the observed vacuum
amplitude, the replacement of each sample and its coefficient. Changing
the status of unused coordinates from interior to exterior has no effect.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Update

open Entropy Kosaki Kosaki.Fiber Matrix

variable {A B W U I R : Type*} [Fintype A] [Fintype B]
    {T : A → B → ℝ} {v : FiberSpace W U} (C : VacuumChart T v)

def transposeVacuum (v : FiberSpace W U) : FiberSpace U W :=
  vector fun u w => v w u

def transposeChart : VacuumChart T (transposeVacuum v) where
  e := (Equiv.prodComm _ _).trans C.e
  nonzero _ _ := C.nonzero _ _
  mass _ _ := C.mass _ _

theorem read_interior [Fintype W] [Fintype U] [DecidableEq U]
    (Y : Matrix U U ℝ) (f : A → B → ℝ) :
    C.read (act W Y (encode C f)) = scalar (transposeChart C) Y f := rfl

def chartAmplitude (z : A × B) :=
  let r := C.e.symm z
  v r.1 r.2

def chartReplace (e : W ≃ I × R) (z : A × B) (i : I) :=
  let r := C.e.symm z
  C.e (replace e r.1 i, r.2)

def chartCoefficient (e : W ≃ I × R) (p : R → I → ℝ) (z : A × B) (i : I) :=
  coefficient e p (C.e.symm z).1 i

variable [Fintype W] [Fintype I] [Fintype R] [DecidableEq W] [DecidableEq R]
    (e : W ≃ I × R) (p : R → I → ℝ)

theorem scalar_chart (hp : ∀ d i, 0 ≤ p d i) (hs : ∀ d, ∑ i, p d i = 1)
    (f : A → B → ℝ) (a : A) (b : B) :
    scalar C (conditional e p).matrix f a b =
      (∑ i, chartCoefficient C e p (a,b) i *
        (Function.uncurry f (chartReplace C e (a,b) i) *
          chartAmplitude C (chartReplace C e (a,b) i))) / chartAmplitude C (a,b) := by
  let r := C.e.symm (a,b)
  let u w := f (C.e (w,r.2)).1 (C.e (w,r.2)).2 * v w r.2
  change (((conditional e p).matrix *ᵥ u) r.1) / _ = _
  rw [conditional_mulVec e p hp hs]
  simp only [chartCoefficient, chartAmplitude, chartReplace, Equiv.symm_apply_apply]
  rfl

variable {W' U' R' : Type*} [Fintype W'] [Fintype R'] [DecidableEq W'] [DecidableEq R']
    {v' : FiberSpace W' U'} (C' : VacuumChart T v') (e' : W' ≃ I × R') (p' : R' → I → ℝ)

theorem scalar_chart_eq (hp : ∀ d i, 0 ≤ p d i) (hs : ∀ d, ∑ i, p d i = 1)
    (hp' : ∀ d i, 0 ≤ p' d i) (hs' : ∀ d, ∑ i, p' d i = 1)
    (hv : ∀ z, chartAmplitude C z = chartAmplitude C' z)
    (hr : ∀ z i, chartReplace C e z i = chartReplace C' e' z i)
    (hc : ∀ z i, chartCoefficient C e p z i = chartCoefficient C' e' p' z i)
    (f : A → B → ℝ) :
    scalar C (conditional e p).matrix f = scalar C' (conditional e' p').matrix f := by
  funext a b
  rw [scalar_chart C e p hp hs, scalar_chart C' e' p' hp' hs', hv]
  refine congrArg (· / _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [hr,hc,hv]

end UniqueCFT.StripWindow.Update
end
