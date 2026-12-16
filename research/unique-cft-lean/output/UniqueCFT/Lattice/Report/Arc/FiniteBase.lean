module

public import UniqueCFT.Analysis.Rigidity.Arc.Reading
public import UniqueCFT.Lattice.Report.Null.Ring
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Fixed homogeneous order on the quotient by the simultaneous
Taylor equations. The rectangular array of coefficients supplies
a finite spanning family even when the equations are redundant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc.QuotientRing

open MvPowerSeries
open Report.Null (Base)
open scoped Classical

variable {σ : Type} (f : σ → MvPowerSeries σ ℝ) (N : ℕ)

def base (h : ∀ i, constantCoeff (f i) = 0) : Base (QuotientRing σ f N) where
  residue := residue f N h
  order := N+1
  nil := residue_nil f N h

theorem base_read (h : ∀ i, constantCoeff (f i) = 0) (p : MvPowerSeries σ ℝ) :
    (base f N h).residue (read f N p) = constantCoeff p := rfl

variable [Fintype σ]

theorem finite_of_read {A : Type} [CommRing A] [Algebra ℝ A]
    (φ : MvPowerSeries σ ℝ →ₐ[ℝ] A) (hs : Function.Surjective φ)
    (ht : IsLocalRing.maximalIdeal (MvPowerSeries σ ℝ)^(N+1) ≤ RingHom.ker φ.toRingHom) :
    FiniteDimensional ℝ A := by
  let T : (↥(Jet.box σ N) → ℝ) →ₗ[ℝ] A :=
    { toFun := fun r => ∑ d : ↥(Jet.box σ N), r d • ∏ i, φ (X i) ^ d.val i
      map_add' := fun _ _ => by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply,smul_assoc,RingHom.id_apply,Finset.smul_sum] }
  apply Module.Finite.of_surjective T
  intro x
  obtain ⟨p,rfl⟩ := hs x
  refine ⟨fun d => coeff d.val p,?_⟩
  rw [read_box φ ht p,←Finset.sum_coe_sort]
  change (∑ d : ↥(Jet.box σ N), coeff d.val p • ∏ i, φ (X i) ^ d.val i) = _
  exact Finset.sum_congr rfl fun _ _ => Algebra.smul_def _ _

instance : FiniteDimensional ℝ (QuotientRing σ f N) :=
  finite_of_read N (read f N) (read_surjective f N) (read_tail f N)

end UniqueCFT.Rigidity.Arc.QuotientRing
end
