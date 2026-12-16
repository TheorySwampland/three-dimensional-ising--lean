module

public import UniqueCFT.Lattice.Report.Arc.Far.OuterMark
public import UniqueCFT.Lattice.Report.Arc.Far.SampleSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iterating a fixed real matrix at the external slots costs
only a fixed power of the lattice mesh. No choice of norm on
the finite coefficient algebra is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Separation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped TensorProduct Classical

variable {ι τ : Type*} {B Y : Type} [CommRing B] [Algebra ℝ B]
    {s : Scale ι} {k : ι → ℕ} {u v : ι → Site} {J K : ι → Local B Y}

open Rigidity.Profile (placeGrid base_one)
namespace Entry

variable {b U : ℕ}

private theorem basis_bound {E : Type} [AddCommGroup E] [Module ℝ E]
    {κ : Type} [Fintype κ] (e : Module.Basis κ ℝ E) (r : E →ₗ[ℝ] ℝ)
    (x : E) {C : ℝ} (h : ∀ i, |e.coord i x| ≤ C) :
    |r x| ≤ (∑ i, |r (e i)|) * C := by
  conv_lhs => rw [← e.sum_repr x,map_sum]
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul,smul_eq_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem matrix_growth {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hb : 2 ≤ b) (T : Module.End ℝ E) (v : E) (l : E →ₗ[ℝ] ℝ) :
    ∃ Q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, |l ((T^m) v)| ≤ C * ((b:ℝ)^m)^Q := by
  let e := Module.finBasis ℝ E
  let K := ∑ i, ∑ j, |e.coord i (T (e j))|
  let D := ∑ i, |e.coord i v|
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hg (m : ℕ) (i) : |e.coord i ((T^m) v)| ≤ K^m * D := by
    induction m generalizing i with
    | zero =>
      rw [pow_zero,pow_zero,one_mul,one_apply_eq_self]
      exact Finset.single_le_sum (f := fun i => |e.coord i v|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    | succ m ih =>
      rw [pow_succ',mul_apply_eq_comp]
      refine (basis_bound e ((e.coord i).comp T) ((T^m) v) ih).trans ?_
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, |e.coord i (T (e j))|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
        (mul_nonneg (pow_nonneg hK _) hD)
  obtain ⟨Q,hQ⟩ := pow_unbounded_of_one_lt K (base_one hb)
  have hc : 0 ≤ ∑ i, |l (e i)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨Q,(∑ i, |l (e i)|)*D,mul_nonneg hc hD,fun m => ?_⟩
  refine (basis_bound e l ((T^m) v) (hg m)).trans ?_
  rw [mul_assoc,mul_comm D,←pow_mul,Nat.mul_comm m Q,pow_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK hQ.le m) hD) hc

variable [FiniteDimensional ℝ B] [Fintype τ]

theorem marks {E : τ → Type} [∀ t, AddCommGroup (E t)] [∀ t, Module ℝ (E t)]
    [∀ t, FiniteDimensional ℝ (E t)] (a : Y) (hb : 2 ≤ b)
    (M : ∀ t, E t →ₗ[ℝ] Local B Y) (T : ∀ t, Module.End ℝ (E t)) (v : ∀ t, E t) :
    Framed ((Sample.scale τ 1 (U+1)).pull (point (b := b)))
      (fun i => i.point.u) (fun i => i.point.width)
      (fun i => Far.bundle (fun t => shiftA B Y (placeGrid i.y t) (M t (((T t)^i.n) (v t))))) := by
  apply Sample.marks a (point (b := b) (A := U)) M (fun t i => ((T t)^i.n) (v t))
  intro t l
  obtain ⟨Q,C,hC,h⟩ := matrix_growth hb (T t) (v t) l
  refine Scale.coarse_iff.mpr ⟨Q,C,hC,fun i => ?_⟩
  change _ ≤ C*i.point.H^Q
  rw [i.mesh]
  exact h i.n

end Entry

end UniqueCFT.Report.Arc.Far
end

