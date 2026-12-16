module

public import UniqueCFT.Entropy.Curve.CopyBase
import Mathlib.Tactic.Linarith

/-! Compression against the isometry preserves the linear reading of
each test. The two Hilbert norms in the objective can only decrease. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.RecordCopy

open scoped TensorProduct

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {J : H →ₗᵢ[ℂ] K}

theorem norm_compressed {x : H} {y : K} (h : ∀ z, inner ℂ y (J z) = inner ℂ x z) :
    ‖x‖ ≤ ‖y‖ := by
  have he := (Complex.re_le_norm _).trans (norm_inner_le_norm y (J x))
  have hs : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [h,J.norm_map,hs] at he
  nlinarith only [he,norm_nonneg x,norm_nonneg y]

variable [CompleteSpace H] [CompleteSpace K] {x : H →L[ℂ] H} {X : K →L[ℂ] K}
    {A B : VonNeumannAlgebra H} {C D : VonNeumannAlgebra K} {Ω : H} {t : ℝ}

def pull (J : H →ₗᵢ[ℂ] K) (Y : K →L[ℂ] K) : H →L[ℂ] H :=
  J.toContinuousLinearMap.adjoint.comp (Y.comp J.toContinuousLinearMap)

theorem inner_pull (J : H →ₗᵢ[ℂ] K) (Y : K →L[ℂ] K) (v z : H) :
    inner ℂ (Y (J v)) (J z) = inner ℂ (pull J Y v) z :=
  (ContinuousLinearMap.adjoint_inner_left J.toContinuousLinearMap z (Y (J v))).symm

theorem inner_star_pull (J : H →ₗᵢ[ℂ] K) (Y : K →L[ℂ] K) (v z : H) :
    inner ℂ (star Y (J v)) (J z) = inner ℂ (star (pull J Y) v) z := by
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  exact (ContinuousLinearMap.adjoint_inner_right J.toContinuousLinearMap v (Y (J z))).symm

theorem Acts.inner_mul (h : Acts J x X) (Y : K →L[ℂ] K) (v z : H) :
    inner ℂ (X (Y (J v))) (J z) = inner ℂ (x (pull J Y v)) z := by
  rw [←ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.star_eq_adjoint,
    h.2,inner_pull,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]

theorem compress_trial (ha : ∀ X ∈ C, ∃ x ∈ A, Acts J x X)
    (hb : ∀ Y ∈ D, pull J Y ∈ B) (u : Trial C D) :
    ∃ v : Trial A B,
      (∀ z, inner ℂ (u.joint (J Ω)) (J z) = inner ℂ (v.joint Ω) z) ∧
      ∀ z, inner ℂ (u.reference (J Ω)) (TensorProduct.mapIsometry J J z) =
        inner ℂ (v.reference Ω) z := by
  choose x hx hx' using fun i => ha _ (u.mem_left i)
  let v : Trial A B := ⟨u.n,x,fun i => pull J (u.right i),hx,fun i => hb _ (u.mem_right i)⟩
  refine ⟨v,?_,?_⟩
  · intro z
    rw [Trial.joint,Trial.joint,sum_inner,sum_inner]
    exact Finset.sum_congr rfl fun i _ => (hx' i).inner_mul _ _ _
  intro z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,inner_add_right,ha,hb,inner_add_right]
  | tmul a b =>
    change inner ℂ (u.reference (J Ω)) (J a ⊗ₜ[ℂ] J b) = _
    rw [Trial.reference,Trial.reference,sum_inner,sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.inner_tmul,TensorProduct.inner_tmul,(hx' i).2,J.inner_map_map,
      inner_star_pull]

theorem upper (hΩ : ‖Ω‖ = 1) (ha : ∀ X ∈ C, ∃ x ∈ A, Acts J x X)
    (hb : ∀ Y ∈ D, pull J Y ∈ B) (ht : 0 < t) :
    resolvent (J Ω) C D t ≤ resolvent Ω A B t := by
  apply ciSup_le
  intro u
  obtain ⟨v,hj,hr⟩ := compress_trial (Ω := Ω) ha hb u
  refine le_trans ?_ (v.le_resolvent hΩ ht)
  have he : inner ℂ (J Ω) (u.joint (J Ω)) = inner ℂ Ω (v.joint Ω) := by
    rw [←inner_conj_symm (J Ω) _,←inner_conj_symm Ω _,hj]
  rw [Trial.objective,Trial.objective,he]
  exact sub_le_sub le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_compressed hj) 2) ht.le)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_compressed hr) 2))

end UniqueCFT.Entropy.PulseWord.Algebra.RecordCopy
end
