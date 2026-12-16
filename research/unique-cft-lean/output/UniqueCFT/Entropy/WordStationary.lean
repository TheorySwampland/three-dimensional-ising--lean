module

public import UniqueCFT.Entropy.WordDiagonalize
import Mathlib.Tactic.Linarith

/-!
# Stationarity of the finite-side variational problem

For one finite side, every operator in the join is a finite sum of
products. The two quadratic forms of a trial are evaluated by the joint
and product states on the same concrete operator. A stationary equation
therefore determines the optimal value.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {Ω : H} {t : ℝ}

namespace Trial

def operator (u : Trial A B) : H →L[ℂ] H := ∑ i, u.left i * u.right i

theorem operator_apply (u : Trial A B) (Ω : H) : u.operator Ω = u.joint Ω := by
  simp only [operator, sum_apply, mul_apply_eq_comp, joint]

theorem operator_mem (u : Trial A B) : u.operator ∈ join A B :=
  sum_mem fun i _ => mul_mem (le_join_left _ _ (u.mem_left i)) (le_join_right _ _ (u.mem_right i))

theorem exists_operator (hf : Factor A) (hab : Apart A B) {x : H →L[ℂ] H}
    (hx : x ∈ join A B) : ∃ u : Trial A B, u.operator = x := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hf
  let f : Chart A n := e
  let k : Fin (n*n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  refine ⟨⟨n*n, fun i => f.unit (k i).1 (k i).2,
    fun i => f.coefficient x (k i).1 (k i).2, fun i => f.unit_mem _ _,
    fun i => f.coefficient_in_partner hab hn hx _ _⟩, ?_⟩
  exact (k.sum_comp (fun z => f.unit z.1 z.2 * f.coefficient x z.1 z.2)).trans
    ((Fintype.sum_prod_type _).trans (f.reconstruct x))

theorem product_value (u v : Trial A B) (hab : Apart A B)
    {φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (hφ : ∀ a ∈ A, ∀ b ∈ B, φ (a*b) = expect Ω a * expect Ω b) :
    φ (u.operator * star v.operator) = inner ℂ (u.reference Ω) (v.reference Ω) := by
  rw [operator, operator, star_sum, Finset.sum_mul, map_sum, reference, reference, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc := VonNeumannAlgebra.mem_commutant_iff.mp
    (hab (star_mem (v.mem_left j))) _ (star_mem (v.mem_right j))
  rw [star_mul, hc, hab.interchange (star_mem (v.mem_left j)) (u.mem_right i),
    hφ _ (mul_mem (u.mem_left i) (star_mem (v.mem_left j))) _
      (mul_mem (u.mem_right i) (star_mem (v.mem_right j))), TensorProduct.inner_tmul]
  have e (a b : H →L[ℂ] H) : expect Ω (a * star b) = inner ℂ ((star a) Ω) ((star b) Ω) := by
    simpa only [star_star] using expect_star_mul Ω (star a) (star b)
  rw [e, e]

theorem stationary (u : Trial A B) (hΩ : ‖Ω‖ = 1) (ht : 0 < t)
    (he : ∀ v : Trial A B, (inner ℂ Ω (v.joint Ω)).re =
      t * (inner ℂ (u.joint Ω) (v.joint Ω)).re +
        (inner ℂ (v.reference Ω) (u.reference Ω)).re) :
    resolvent Ω A B t = (inner ℂ Ω (u.joint Ω)).re := by
  have hu : (inner ℂ Ω (u.joint Ω)).re =
      t * ‖u.joint Ω‖ ^ 2 + ‖u.reference Ω‖ ^ 2 := by
    have e := he u
    rwa [← inner_self_eq_norm_sq (𝕜 := ℂ) (u.joint Ω),
      ← inner_self_eq_norm_sq (𝕜 := ℂ) (u.reference Ω)]
  refine le_antisymm (ciSup_le ?_) ((le_of_eq ?_).trans (u.le_resolvent hΩ ht))
  · intro v
    have h₁ := mul_nonneg ht.le (sq_nonneg ‖u.joint Ω - v.joint Ω‖)
    have h₂ := sq_nonneg ‖v.reference Ω - u.reference Ω‖
    rw [norm_sub_sq (𝕜 := ℂ)] at h₁ h₂
    change 0 ≤ t * (‖u.joint Ω‖ ^ 2 - 2 * (inner ℂ (u.joint Ω) (v.joint Ω)).re +
      ‖v.joint Ω‖ ^ 2) at h₁
    change 0 ≤ ‖v.reference Ω‖ ^ 2 -
      2 * (inner ℂ (v.reference Ω) (u.reference Ω)).re + ‖u.reference Ω‖ ^ 2 at h₂
    unfold objective
    linarith only [hu, he v, h₁, h₂]
  · unfold objective
    linarith only [hu]

end Trial

theorem resolvent_of_equation (hf : Factor A) (hab : Apart A B)
    (hΩ : ‖Ω‖ = 1) (ht : 0 < t) {φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (hφ : ∀ a ∈ A, ∀ b ∈ B, φ (a*b) = expect Ω a * expect Ω b)
    {x : H →L[ℂ] H} (hx : x ∈ join A B)
    (he : ∀ y ∈ join A B, expect Ω y =
      (t : ℂ) * expect Ω (star x * y) + φ (y * star x)) :
    resolvent Ω A B t = (expect Ω x).re := by
  obtain ⟨u, rfl⟩ := Trial.exists_operator hf hab hx
  rw [expect_apply, Trial.operator_apply]
  apply u.stationary hΩ ht
  intro v
  have h := congrArg Complex.re (he _ v.operator_mem)
  rw [expect_star_mul, Trial.product_value _ _ hab hφ, expect_apply, Complex.add_re,
    Complex.re_ofReal_mul, Trial.operator_apply, Trial.operator_apply] at h
  exact h

end UniqueCFT.Entropy.PulseWord.Algebra
end
