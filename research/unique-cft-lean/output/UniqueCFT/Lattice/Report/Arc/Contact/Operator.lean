module

public import UniqueCFT.Lattice.Report.Arc.Contact.Rapid
public import UniqueCFT.Lattice.Report.Arc.Far.InteriorSlot
import Mathlib.Tactic.Positivity

/-! A fixed finite pair of bases turns arbitrary real scalar tests
of the marked interior into an operator norm estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Contact

open QFTModel.Ising3D Null Radial Resampling Filter
open scoped TensorProduct Topology Classical

variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem vector_decay {f : ℕ → Z} (r : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j)
    (hf : ∀ l : Z →ₗ[ℝ] ℝ, Tendsto (fun j => r j * l (f j)) atTop (𝓝 0)) :
    Tendsto (fun j => r j * ‖f j‖) atTop (𝓝 0) := by
  let e := Module.finBasis ℝ Z
  have he (i) : Tendsto (fun j => (r j * e.coord i (f j)) • e i) atTop (𝓝 0) := by
    simpa only [zero_smul] using (hf (e.coord i)).smul_const (e i)
  have ht := (tendsto_finsetSum Finset.univ (fun i _ => he i)).norm
  simp only [Finset.sum_const_zero,norm_zero] at ht
  refine ht.congr fun j => ?_
  simp only [mul_smul,← Finset.smul_sum]
  have h : ∑ i, e.coord i (f j) • e i = f j := e.sum_repr _
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hr _)]

theorem operator_decay {f : ℕ → X →L[ℝ] Z} (r : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j)
    (hf : ∀ x : X, ∀ l : Z →ₗ[ℝ] ℝ, Tendsto (fun j => r j * l (f j x)) atTop (𝓝 0)) :
    Tendsto (fun j => r j * ‖f j‖) atTop (𝓝 0) := by
  let e := Module.finBasis ℝ X
  let c := fun i => (e.coord i).toContinuousLinearMap
  have he (i) : Tendsto (fun j => ‖c i‖ * (r j * ‖f j (e i)‖)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (vector_decay (f := fun j => f j (e i)) r hr (hf _)).const_mul ‖c i‖
  have ht := tendsto_finsetSum Finset.univ (fun i _ => he i)
  rw [Finset.sum_const_zero] at ht
  refine squeeze_zero (fun j => mul_nonneg (hr j) (norm_nonneg _)) (fun j => ?_) ht
  have hu : f j = ∑ i, (c i).smulRight (f j (e i)) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [sum_apply]
    have hx := congrArg (f j) (e.sum_repr x).symm
    rw [map_sum] at hx
    exact hx.trans (Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl)
  refine (mul_le_mul_of_nonneg_left ((congrArg norm hu).le.trans (norm_sum_le _ _)) (hr _)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by rw [ContinuousLinearMap.norm_smulRight_apply,mul_left_comm]

variable {A B Y H U : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [Fintype Y]
    [AddCommGroup H] [Module ℝ H] [AddCommGroup U] [Module ℝ U]
    {b : Null.Base A} {D : Differential A B}
    {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {V : Local B Y}
    {n : ℕ} {L : Local B Y →ₗ[B] Mark B H}

theorem interior_operator (hn : 2 ≤ n) (c : Null.Base B)
    (hr : RegularEnergy w a (D.project.toLinearMap.rTensor _ q))
    (hV : Ratio w a V (D.dot.rTensor _ q))
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended c w a (D.project.toLinearMap.rTensor _ q), L F = 0)
    {M M' : Mark A U →ₗ[A] Local A Y}
    (hM : ∀ u, M u - M' u ∈ extended b w a q)
    (E : X →ₗ[ℝ] Mark A U) (G : Mark B H →ₗ[ℝ] Z) (m : ℕ) :
    Tendsto (fun j => (n:ℝ)^(m*j) *
      ‖Far.interiorSlot D M V L E G hn j - Far.interiorSlot D M' V L E G hn j‖) atTop (𝓝 0) := by
  refine operator_decay (f := fun j => Far.interiorSlot D M V L E G hn j -
    Far.interiorSlot D M' V L E G hn j) (fun j => (n:ℝ)^(m*j)) (fun _ => by positivity) ?_
  intro x l
  have ht := interior_change hn c hr hV hL hz hM (E x) (l.comp G) m
  simpa only [sub_apply,Far.interiorSlot_apply,LinearMap.comp_apply,map_sub] using ht

end UniqueCFT.Report.Arc.Contact
end
