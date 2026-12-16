module

public import UniqueCFT.Lattice.Report.Arc.Far.InteriorWindow
public import UniqueCFT.Lattice.Report.Arc.Far.Entry
public import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The change of scale of the marker is a finite matrix power.
Its growth exponent is independent of the requested seminorm on
the interior insertion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null
open Rigidity.Profile (base_one)
open scoped Classical TensorProduct

variable {A B Y U : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup U] [Module ℝ U]

def interiorLinear (D : Differential A B) (M : Mark A U →ₗ[A] Local A Y)
    (V : Local B Y) (χ : Site →₀ ℝ) : Mark A U →ₗ[ℝ] Local B Y :=
  let P := (D.project.toLinearMap.rTensor _).comp (M.restrictScalars ℝ)
  let Q := (D.dot.rTensor _).comp (M.restrictScalars ℝ)
  Q + (((prod B Y).flip (insertions V χ)).restrictScalars ℝ).comp P

theorem interiorLinear_apply (D : Differential A B) (M : Mark A U →ₗ[A] Local A Y)
    (V : Local B Y) (χ : Site →₀ ℝ) (u : Mark A U) :
    interiorLinear D M V χ u = interior D M u V χ :=
  (interior_apply D M u V χ).symm

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ U]

theorem interior_growth (D : Differential A B) (M : Mark A U →ₗ[A] Local A Y)
    (T : Module.End ℝ (Mark A U)) (v : Mark A U) (V : Local B Y)
    {b : ℕ} (hb : 2 ≤ b) :
    ∃ Q : ℕ, ∀ p : ℕ, ∃ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k l : ℕ,
      total p (interior D M ((T^k) v) V (taper hb l 0)) ≤
        C * ((b:ℝ)^k)^Q * ((b:ℝ)^l)^s := by
  let e := Module.finBasis ℝ (Mark A U)
  choose d K hK h using fun i => Entry.matrix_growth hb T v (e.coord i)
  let Q := Finset.univ.sup d
  refine ⟨Q,fun p => ?_⟩
  choose C hC hc using fun i => fixed_interior D M (e i) V hb p
  refine ⟨3+p,∑ i, K i*C i,Finset.sum_nonneg (fun i _ => mul_nonneg (hK i) (hC i)),?_⟩
  intro k l
  let χ := taper hb l 0
  let z := (T^k) v
  have he : interior D M z V χ = ∑ i, e.coord i z • interior D M (e i) V χ := by
    have hh := congrArg (interiorLinear D M V χ) (e.sum_repr z)
    rw [map_sum] at hh
    simp only [map_smul,interiorLinear_apply] at hh
    exact hh.symm
  rw [he,Finset.sum_mul,Finset.sum_mul]
  refine (total_sum_le _ _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [total_smul]
  have h₁ : |e.coord i z| ≤ K i * ((b:ℝ)^k)^Q :=
    (h i k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (one_le_pow₀ (base_one hb).le) (Finset.le_sup (f := d) (Finset.mem_univ i))) (hK i))
  refine (mul_le_mul h₁ (hc i l) (total_nonneg _ _) (mul_nonneg (hK i) (by positivity))).trans_eq ?_
  ring

end UniqueCFT.Report.Arc.Far
end
