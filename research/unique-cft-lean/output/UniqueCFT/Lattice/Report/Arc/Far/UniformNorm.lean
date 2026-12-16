module

public import UniqueCFT.Lattice.Report.Arc.Far.UniformFramed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single cutoff and a single seminorm control all coordinates
of a varying insertion in any finite-dimensional target. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Separation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped TensorProduct Classical

variable {ι Z : Type*} {B Y H : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H] {L : Local B Y →ₗ[B] Mark B H}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [Fintype Y] {b : Null.Base B} {w : Radial.Weight} {a : Y}
    {q : B ⊗[ℝ] Radial.Space Y} {s : Scale ι} {k : ι → ℕ} {u : ι → Site}
    {J : ι → Local B Y}
    {E : ℝ → Type} [∀ e, AddCommGroup (E e)] [∀ e, Module ℝ (E e)]
    {U : ∀ e, Local B Y →ₗ[B] Mark B (E e)}
    {M : ∀ e, Mark B (E e) →ₗ[B] Local B Y}

theorem Framed.uniform_norm (h : Framed s u k J)
    (hu : Short s (fun i => latticeRadius (u i))) (hk : near s k)
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ Resampling.extended b w a q, L F = 0)
    (hq : Resampling.RegularEnergy w a q) (D : Mark B H →ₗ[ℝ] Z)
    (hs : Spectrum (E := fun e => Mark B (E e)) b w a q U M)
    (hU : let _ := localTopology Y; ∀ e, ScalarRead (U e)) :
    ∃ Q : ℕ, ∀ N : ℕ, ∃ R : Finset ℝ, ∀ S : Finset ℝ, R ⊆ S →
      ∃ t : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ V : Local B Y, ∀ i,
        s.gap i ^ N * ‖D (L (Arc.prod B Y (J i)
          (shiftA B Y (u i) (V - ∑ e ∈ S, M e (U e V)))))‖ ≤ C * s.extent i ^ Q * total t V := by
  let β := Module.finBasis ℝ Z
  choose Q hQ using fun j => h.uniform hu hk hL hz hq ((β.coord j).comp D) hs hU
  refine ⟨Finset.univ.sup Q,fun N => ?_⟩
  choose R hR using fun j => hQ j N
  refine ⟨Finset.univ.biUnion R,fun S hS => ?_⟩
  choose t C hC hh using fun j => hR j S (fun _ he => hS
    (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,he⟩))
  refine ⟨Finset.univ.sup t,∑ j, C j * ‖β j‖,
    Finset.sum_nonneg fun j _ => mul_nonneg (hC j) (norm_nonneg _),fun V i => ?_⟩
  let z := D (L (Arc.prod B Y (J i) (shiftA B Y (u i) (V - ∑ e ∈ S, M e (U e V)))))
  have he : ‖z‖ ≤ ∑ j, |β.coord j z| * ‖β j‖ := by
    conv_lhs => rw [← β.sum_repr z]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact le_rfl
  refine (mul_le_mul_of_nonneg_left he (pow_pos (s.gap_pos i) N).le).trans ?_
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [←mul_assoc,mul_right_comm (C j),mul_right_comm (C j * _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (hh j V i).trans ?_
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (s.wide i) (Finset.le_sup hj)) (hC j))
    (total_mono (Finset.le_sup hj) V) (total_nonneg _ _)
    (mul_nonneg (hC j) (pow_pos (s.extent_pos i) _).le)

end UniqueCFT.Report.Arc.Far
end
