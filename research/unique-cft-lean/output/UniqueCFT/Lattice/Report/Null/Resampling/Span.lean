module

public import UniqueCFT.Lattice.Report.Null.Resampling.Restriction
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The physical identities pass to every coefficient in the
closed linear span of actual radial states. In particular they
pass to all directional derivatives along physical curves. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial Instrument
open scoped Classical TensorProduct

variable {A : Type} [CommRing A] [Algebra ℝ A]
  {ν : CriticalState} {p₀ : NormalizationTest} {P : Protocol ν p₀}
  (w : Weight) (a : P.menu.A)

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem span_difference {v : Space P.menu.A}
    (hv : v ∈ (Submodule.span ℝ (P.states w a)).topologicalClosure)
    {i j : ℕ} (hij : i ≤ j) (x : Site → P.menu.A)
    (z : Word P.menu.A j) (u : Word P.menu.A i) :
    score w x (renew z u) (fun _ => a) v - score w x z (fun _ => a) v =
    score w (overwrite (box j) x z) u (fun _ => a) v -
      score w (overwrite (box j) x z) (part hij z) (fun _ => a) v := by
  let D := (score w x (renew z u) (fun _ => a) - score w x z (fun _ => a)) -
    (score w (overwrite (box j) x z) u (fun _ => a) -
      score w (overwrite (box j) x z) (part hij z) (fun _ => a))
  have hs : P.states w a ⊆ (D.ker : Set (Space P.menu.A)) := by
    refine closure_minimal ?_ D.isClosed_ker
    rintro _ ⟨_,W,rfl⟩
    exact sub_eq_zero.mpr (physical_difference W w a hij x z u)
  have hc : (Submodule.span ℝ (P.states w a)).topologicalClosure ≤ D.ker :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hs) D.isClosed_ker
  exact sub_eq_zero.mp (hc hv : D v = 0)

theorem compatible_of_span (q : A ⊗[ℝ] Space P.menu.A)
    (h : ∀ l : A →ₗ[ℝ] ℝ, coefficient l q ∈
      (Submodule.span ℝ (P.states w a)).topologicalClosure) :
    Compatible w a q := by
  intro i j hij x z u
  let b := Module.Basis.ofVectorSpace ℝ A
  apply b.ext_elem
  intro r
  have ht := span_difference w a (h (b.coord r)) hij x z u
  rw [←energy_apply,←energy_apply,←energy_apply,←energy_apply,←map_sub,←map_sub] at ht
  exact ht

theorem compatible_of_state (c : A) {v : Space P.menu.A} (hv : v ∈ P.states w a) :
    Compatible w a (c ⊗ₜ[ℝ] v) := by
  apply compatible_of_span w a
  intro l
  rw [coefficient_tmul]
  exact Submodule.le_topologicalClosure _
    (Submodule.smul_mem _ _ (Submodule.subset_span hv))

end UniqueCFT.Report.Null.Resampling
end
