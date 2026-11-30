module

public import NonzeroQFT.InsertionOSSpace

/-! Finite polynomial matrix elements of powers of the smeared insertion. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open OsterwalderSchraderAxiom
open scoped InnerProductSpace

variable {μ : FieldLaw} {m : FieldMirror}
variable (D : Datum μ m) {v : Point 2} (hv : IsForwardNormal m v)
    {t : ℝ} (ht : 0 ≤ t) (b : Probe m)
    (hb : shiftProbe (t • v) (m.reflectTest b.val) = b.val)

/-- An insertion power acts on each word in the support of a finite polynomial. -/
theorem insertion_pow_polynomial (N : ℕ) (P : Word m →₀ ℂ) :
    (insertion D hv ht b hb ^ N) (polynomial D P) =
      ∑ u ∈ P.support, P u • word D ((insertWord hv ht b)^[N] u) := by
  have hP : (∑ u ∈ P.support, Finsupp.single u (P u)) = P := P.sum_single
  conv_lhs => rw [← hP]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, map_smul]
  change P u • (insertion D hv ht b hb ^ N) (word D u) = _
  rw [insertion_pow_word, iterate_insertWord]

/-- The mixed matrix element is a finite sum of reflected moments for the two insertion chains. -/
theorem inner_insertion_pow_polynomial {v' : Point 2} (hv' : IsForwardNormal m v')
    {t' : ℝ} (ht' : 0 ≤ t') (b' : Probe m)
    (hb' : shiftProbe (t' • v') (m.reflectTest b'.val) = b'.val)
    (N M : ℕ) (P Q : Word m →₀ ℂ) :
    ⟪(insertion D hv ht b hb ^ N) (polynomial D P),
      (insertion D hv' ht' b' hb' ^ M) (polynomial D Q)⟫_ℂ =
      ∑ u ∈ P.support, ∑ w ∈ Q.support,
        star (P u) * Q w * kernel μ m ((insertWord hv ht b)^[N] u) ((insertWord hv' ht' b')^[M] w) := by
  rw [insertion_pow_polynomial D hv ht b hb, insertion_pow_polynomial D hv' ht' b' hb', sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, inner_word, starRingEnd_apply,
    mul_assoc, mul_left_comm]

/-- The squared norm is the real part of the diagonal matrix element of the expanded chains. -/
theorem norm_insertion_pow_polynomial_sq (N : ℕ) (P : Word m →₀ ℂ) :
    ‖(insertion D hv ht b hb ^ N) (polynomial D P)‖ ^ 2 =
      (∑ u ∈ P.support, ∑ w ∈ P.support,
        star (P u) * P w * kernel μ m ((insertWord hv ht b)^[N] u) ((insertWord hv ht b)^[N] w)).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),
    inner_insertion_pow_polynomial D hv ht b hb hv ht b hb]
  rfl

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
