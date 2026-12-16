module

public import UniqueCFT.Lattice.Report.Arc.Far.Control
public import UniqueCFT.Lattice.Report.Arc.Separation.Position
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The translation and truncation estimates required for a marked
pair. An arbitrary but finite prescribed order of decay suffices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Separation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped TensorProduct Classical

variable {B Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]

theorem total_shift (p : ℕ) (u : Site) (F : Local B Y) :
    total p (shiftA B Y u F) ≤ 2*(1+(latticeRadius u:ℝ))^p * total p F := by
  rw [total,total,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [shiftA,coefficient_baseChange]
  exact shiftMap_bound _ _ _

theorem total_truncate (a : Y) (p k : ℕ) (F : Local B Y) :
    total p (truncate a k F) ≤ total p F := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [truncate,coefficient_baseChange]
  exact gauge_cut _ _ _ _

def FiniteOrder (d p : ℕ) (F : ℕ → Local B Y) : Prop :=
  ∀ l : B →ₗ[ℝ] ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
    (1+(k:ℝ))^d * gauge p (coefficient l (F k)) ≤ C

theorem FiniteOrder.total_bound {d p : ℕ} {F : ℕ → Local B Y} (h : FiniteOrder d p F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, (1+(k:ℝ))^d * total p (F k) ≤ C := by
  let b := Module.finBasis ℝ B
  choose C hC he using fun i => h (b.coord i)
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),fun k => ?_⟩
  rw [total,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => he i k

def lengthScale : Scale ℕ where
  extent i := 1+(i:ℝ)
  gap i := 1+(i:ℝ)
  wide _ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  apart _ := le_add_of_nonneg_right (Nat.cast_nonneg _)

omit [FiniteDimensional ℝ B] in
theorem finite_of_rows {F : ℕ → Local B Y} (h : lengthScale.Rows F) (d p : ℕ) :
    FiniteOrder d p F := by
  intro l
  obtain ⟨q,hq⟩ := h l p
  obtain ⟨C,hC,he⟩ := hq (d+q)
  refine ⟨C,hC,fun k => ?_⟩
  have hk := he k
  simp only [lengthScale,pow_add,abs_of_nonneg (apply_nonneg _ _)] at hk
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (1+(k:ℝ))^q)
  rwa [mul_right_comm]

omit [FiniteDimensional ℝ B] in
theorem finite_tail (a : Y) (F : Local B Y) (d p : ℕ) :
    FiniteOrder d p (fun k => F - truncate a k F) :=
  finite_of_rows (trim_error (s := lengthScale) (k := fun k => k) a ⟨1,zero_le_one,fun k => (one_mul (1+(k:ℝ))).ge⟩ F) d p

theorem finite_early {m : ℕ} {x : ℕ → Local B Y} (h : ∀ k, m ≤ k → x k = 0) :
    x ∈ ((localRapid Y).tensor B).sequences := by
  induction m generalizing x with
  | zero =>
    have he : x = 0 := funext fun k => h k (Nat.zero_le _)
    rw [he]
    exact Submodule.zero_mem _
  | succ m ih =>
    have ht := ih (x := fun k => x (k+1)) (fun k hk => h _ (Nat.succ_le_succ hk))
    have he : x = Null.delay _ (x 0) (fun k => x (k+1)) := by
      funext k
      cases k <;> rfl
    rw [he]
    exact ((localRapid Y).tensor B).delayed _ _ ht

end UniqueCFT.Report.Arc.Far
end
