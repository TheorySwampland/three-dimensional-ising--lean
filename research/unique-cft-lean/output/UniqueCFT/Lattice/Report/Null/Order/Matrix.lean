module

public import UniqueCFT.Lattice.Report.Null.Order.Control

/-! Polynomial control in a finite-dimensional coefficient algebra.
Products of controlled families are controlled by summing over
the finitely many intermediate coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Truncation

open QFTModel.Ising3D Radial Resampling
open scoped Classical TensorProduct

abbrev Bundle (A Y : Type) [CommRing A] [Algebra ℝ A] := A ⊗[ℝ] ↥(localized Y)

variable {A Y : Type} [CommRing A] [Algebra ℝ A]
    {P Q : ℕ → Module.End A (Bundle A Y)}

def MatrixControl (P : ℕ → Module.End A (Bundle A Y)) : Prop :=
  ∀ (l : A →ₗ[ℝ] ℝ) (c : A), Control (fun j => entryMap (P j) c l)

namespace MatrixControl

theorem sub (hP : MatrixControl P) (hQ : MatrixControl Q) :
    MatrixControl (fun j => P j - Q j) := by
  intro l c
  have he (j : ℕ) : entryMap (P j - Q j) c l = entryMap (P j) c l - entryMap (Q j) c l := by
    apply LinearMap.ext
    intro f
    exact map_sub (coefficient l) _ _
  simp_rw [he]
  exact (hP l c).sub (hQ l c)

theorem of_rows {T : Module.End A (Bundle A Y)}
    (h : let _ := localTopology Y; ContinuousRows T) :
    MatrixControl (fun _ => T) :=
  fun l c => Control.of_continuous (U := entryMap T c l) (h c l)

theorem lift (A : Type) [CommRing A] [Algebra ℝ A]
    {U : ℕ → Module.End ℝ ↥(localized Y)} (h : Control U) :
    MatrixControl (fun j => (U j).baseChange A) := by
  intro l c
  let _ := localTopology Y
  have : ContinuousSMul ℝ ↥(localized Y) := (local_withSeminorms Y).continuousSMul
  let T : Module.End ℝ ↥(localized Y) := l c • LinearMap.id
  have ht : Continuous T := continuous_const.smul continuous_id
  have he (j : ℕ) : entryMap ((U j).baseChange A) c l = T.comp (U j) := by
    apply LinearMap.ext
    intro f
    change coefficient l ((U j).baseChange A (c ⊗ₜ[ℝ] f)) = l c • U j f
    rw [LinearMap.baseChange_tmul,coefficient_tmul]
  simp_rw [he]
  exact (Control.of_continuous ht).comp h

variable [FiniteDimensional ℝ A]

theorem comp (hP : MatrixControl P) (hQ : MatrixControl Q) :
    MatrixControl (fun j => (P j).comp (Q j)) := by
  intro l c
  let b := Module.finBasis ℝ A
  let U := fun i j => (entryMap (P j) (b i) l).comp (entryMap (Q j) c (b.coord i))
  have he (j : ℕ) : entryMap ((P j).comp (Q j)) c l = ∑ i, U i j := by
    apply LinearMap.ext
    intro f
    rw [LinearMap.sum_apply]
    change coefficient l (P j (Q j (c ⊗ₜ[ℝ] f))) =
      ∑ i, coefficient l (P j (b i ⊗ₜ[ℝ] coefficient (b.coord i) (Q j (c ⊗ₜ[ℝ] f))))
    rw [←map_sum,←map_sum,reassemble]
  simp_rw [he]
  exact Control.sum Finset.univ U fun i => (hP l (b i)).comp (hQ (b.coord i) c)

theorem actual [Fintype Y] (B : Base A) (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) :
    MatrixControl (project B w a q) :=
  fun l c p => project_bound B w a q l c p

end MatrixControl

end UniqueCFT.Report.Null.Truncation
end
