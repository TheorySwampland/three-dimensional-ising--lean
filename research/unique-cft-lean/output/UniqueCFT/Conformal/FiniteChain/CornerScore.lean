module

public import UniqueCFT.Conformal.FiniteChain.Support
import Mathlib.Tactic.Linarith

/-!
# Compression preserves the graph variational problem

The test vector lies in the joint support. Compression keeps the linear
term unchanged and decreases both penalties. In the reverse direction
one finite strong-star test and a simultaneous lift suffice.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain

open UniqueCFT.Modular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Corner

open scoped InnerProductSpace

variable {M : VonNeumannAlgebra H} {Ω : H} {t : ℝ}

private def value (x : H) (t : ℝ) (p : H × H) : ℝ :=
  2 * (⟪x,p.1⟫_ℂ).re - (t * ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)

private def score (M : VonNeumannAlgebra H) (Ω x : H) (t : ℝ) : ℝ :=
  ⨆ X : ↥M, value x t (X.val Ω, star X.val Ω)

private theorem le_score (Ω x : H) (ht : 0 < t) {X} (hX : X ∈ M) :
    value x t (X Ω, star X Ω) ≤ score M Ω x t := by
  refine le_ciSup (f := fun A : ↥M => value x t (A.val Ω, star A.val Ω)) ?_ ⟨X,hX⟩
  refine ⟨‖x‖ ^ 2 / t, Set.forall_mem_range.mpr fun A => ?_⟩
  have hi := (Complex.re_le_norm ⟪x,A.val Ω⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [le_div_iff₀ ht]
  change (2 * (⟪x,A.val Ω⟫_ℂ).re - (t * ‖A.val Ω‖ ^ 2 + ‖star A.val Ω‖ ^ 2)) * t ≤ _
  nlinarith only [sq_nonneg (‖x‖ - t * ‖A.val Ω‖), mul_nonneg ht.le (sq_nonneg ‖star A.val Ω‖),
    mul_le_mul_of_nonneg_left hi ht.le]

variable (c : Corner M Ω) (x : c.K)

private theorem compress_value (ht : 0 < t) (X : H →L[ℂ] H) :
    value x.val t (X Ω, star X Ω) ≤
      value x t (c.compress X ⟨Ω,c.home⟩, star (c.compress X) ⟨Ω,c.home⟩) := by
  rw [compress, Support.compress_star]
  let Q := c.K.toSubmodule.orthogonalProjectionOnto
  change 2 * (⟪x.val,X Ω⟫_ℂ).re - (t * ‖X Ω‖ ^ 2 + ‖star X Ω‖ ^ 2) ≤
    2 * (⟪x,Q (X Ω)⟫_ℂ).re - (t * ‖Q (X Ω)‖ ^ 2 + ‖Q (star X Ω)‖ ^ 2)
  have he : ⟪x,Q (X Ω)⟫_ℂ = ⟪x.val,X Ω⟫_ℂ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left x _
  have hb (v : H) : ‖Q v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (c.K.toSubmodule.norm_orthogonalProjectionOnto_apply_le _) _
  rw [he]
  exact sub_le_sub le_rfl (add_le_add (mul_le_mul_of_nonneg_left (hb _) ht.le) (hb _))

private theorem lift_value (ht : 0 < t) {X} (hX : X ∈ M) :
    value x t (c.compress X ⟨Ω,c.home⟩, star (c.compress X) ⟨Ω,c.home⟩) ≤ score M Ω x.val t := by
  obtain ⟨Z,hZ,he⟩ := c.restrict_action hX
  have h := le_score Ω x.val ht hZ
  obtain ⟨h₁,h₂⟩ := he ⟨Ω,c.home⟩
  change Z Ω = _ at h₁
  change star Z Ω = _ at h₂
  rw [h₁,h₂] at h
  exact h

private theorem score_le (ht : 0 < t) :
    score c.algebra ⟨Ω,c.home⟩ x t ≤ score M Ω x.val t := by
  let w : c.K := ⟨Ω,c.home⟩
  let D := {p : c.K × c.K | value x t p ≤ score M Ω x.val t}
  have hc : IsClosed D := isClosed_le (by unfold value; fun_prop) continuous_const
  apply ciSup_le
  intro Y
  change (Y.val w, star Y.val w) ∈ D
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε he
  obtain ⟨X,hX,h⟩ := c.approx_family Y.property (fun _ : Unit => w) he
  refine ⟨(c.compress X w, star (c.compress X) w), c.lift_value x ht hX, ?_⟩
  rw [dist_comm, Prod.dist_eq]
  exact max_lt (h ()).1 (h ()).2

/-- The variational value is insensitive to the unused orthogonal
complement of the joint support. -/
theorem score_eq {t : ℝ} (ht : 0 < t) :
    (⨆ X : ↥c.algebra, 2 * (inner ℂ x (X.val (⟨Ω,c.home⟩ : c.K))).re -
      (t * ‖X.val ⟨Ω,c.home⟩‖ ^ 2 + ‖star X.val ⟨Ω,c.home⟩‖ ^ 2)) =
    ⨆ X : ↥M, 2 * (inner ℂ x.val (X.val Ω)).re -
      (t * ‖X.val Ω‖ ^ 2 + ‖star X.val Ω‖ ^ 2) := by
  change score c.algebra ⟨Ω,c.home⟩ x t = score M Ω x.val t
  refine le_antisymm (c.score_le x ht) (ciSup_le fun A => ?_)
  exact (c.compress_value x ht A.val).trans
    (le_score (M := c.algebra) (X := c.compress A.val) (⟨Ω,c.home⟩ : c.K) x ht (c.mem A.property))

end Corner

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain
end
