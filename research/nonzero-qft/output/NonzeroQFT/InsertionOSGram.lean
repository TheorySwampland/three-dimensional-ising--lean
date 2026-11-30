module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Algebra.Star.BigOperators

/-!
# Gram form of finite words

A positive semidefinite reflection kernel gives a positive definite form on the
quotient by its null space. A symmetric insertion on words preserves that null space.
-/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

variable {ι : Type*}

/-- The sesquilinear extension of a kernel on basis words, conjugate-linear in the first slot. -/
def gram (K : ι → ι → ℂ) : (ι →₀ ℂ) →ₛₗ[starRingEnd ℂ] (ι →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.lsum ℂ fun a =>
    (LinearMap.toSpanSingleton ℂ _ (Finsupp.lift ℂ ℂ ι (K a))).comp (starLinearEquiv ℂ).toLinearMap

/-- Expanding the Gram form in the two finite supports. -/
theorem gram_eq_sum (K : ι → ι → ℂ) (P Q : ι →₀ ℂ) :
    gram K P Q = P.sum (fun a c => Q.sum fun b d => star c * d * K a b) := by
  classical
  simp only [gram, Finsupp.lsum_apply, Finsupp.sum, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, starLinearEquiv_apply, LinearMap.toSpanSingleton_apply,
    LinearMap.smul_apply, Finsupp.lift_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

@[simp] theorem gram_single_single (K : ι → ι → ℂ) (a b : ι) (c d : ℂ) :
    gram K (Finsupp.single a c) (Finsupp.single b d) = star c * d * K a b := by
  simp [gram_eq_sum, Finsupp.sum_single_index]

/-- A Hermitian kernel induces a Hermitian Gram form. -/
theorem gram_hermitian (K : ι → ι → ℂ) (hK : ∀ a b, star (K a b) = K b a) (P Q : ι →₀ ℂ) :
    star (gram K P Q) = gram K Q P := by
  classical
  simp only [gram_eq_sum, Finsupp.sum, star_sum, star_mul, star_star, hK]
  rw [Finset.sum_comm]
  congr 1 with b
  congr 1 with a
  ac_rfl

/-- Extend a map of basis words linearly, summing coefficients of coincident images. -/
def action (j : ι → ι) : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ j

@[simp] theorem action_single (j : ι → ι) (a : ι) (c : ℂ) :
    action j (Finsupp.single a c) = Finsupp.single (j a) c :=
  Finsupp.mapDomain_single

/-- A symmetric insertion identity on basis words extends to all finite polynomials. -/
theorem gram_action_symm (K : ι → ι → ℂ) (j : ι → ι)
    (hj : ∀ a b, K (j a) b = K a (j b)) (P Q : ι →₀ ℂ) :
    gram K (action j P) Q = gram K P (action j Q) := by
  have h : (gram K).comp (action j) = (gram K).compl₂ (action j) := by
    apply Finsupp.lhom_ext
    intro a c
    apply Finsupp.lhom_ext
    intro b d
    simp [hj]
  exact LinearMap.congr_fun (LinearMap.congr_fun h P) Q

/-- The pre-inner-product data before dividing by the null space. -/
@[instance_reducible]
def gramCore (K : ι → ι → ℂ) (hK : ∀ a b, star (K a b) = K b a)
    (hpos : ∀ P, 0 ≤ (gram K P P).re) : PreInnerProductSpace.Core ℂ (ι →₀ ℂ) where
  inner P Q := gram K P Q
  conj_inner_symm P Q := gram_hermitian K hK Q P
  re_inner_nonneg := hpos
  add_left P Q R := LinearMap.congr_fun ((gram K).map_add P Q) R
  smul_left P Q c := LinearMap.congr_fun ((gram K).map_smulₛₗ c P) Q

/-- Left radical of the Gram form. For a Hermitian kernel it is also the right radical. -/
def radical (K : ι → ι → ℂ) : Submodule ℂ (ι →₀ ℂ) := LinearMap.ker (gram K)

theorem mem_radical_iff_forall (K : ι → ι → ℂ) (P : ι →₀ ℂ) :
    P ∈ radical K ↔ ∀ Q, gram K P Q = 0 := by
  rw [radical, LinearMap.mem_ker, LinearMap.ext_iff]
  rfl

/-- A null polynomial for a positive semidefinite Gram form is orthogonal to every polynomial. -/
theorem mem_radical_iff (K : ι → ι → ℂ) (hK : ∀ a b, star (K a b) = K b a)
    (hpos : ∀ P, 0 ≤ (gram K P P).re) (P : ι →₀ ℂ) :
    P ∈ radical K ↔ gram K P P = 0 := by
  rw [mem_radical_iff_forall]
  refine ⟨fun h => h P, fun hP Q => ?_⟩
  let : PreInnerProductSpace.Core ℂ (ι →₀ ℂ) := gramCore K hK hpos
  have h := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) P Q
  change ‖gram K P Q‖ * ‖gram K Q P‖ ≤ (gram K P P).re * (gram K Q Q).re at h
  rw [hP, Complex.zero_re, zero_mul, ← gram_hermitian K hK P Q, norm_star] at h
  by_contra hPQ
  exact (not_lt_of_ge h) (mul_pos (norm_pos_iff.mpr hPQ) (norm_pos_iff.mpr hPQ))

/-- The Gram form on classes modulo the radical. -/
def quotientGram (K : ι → ι → ℂ) (hK : ∀ a b, star (K a b) = K b a) :
    ((ι →₀ ℂ) ⧸ radical K) →ₛₗ[starRingEnd ℂ] ((ι →₀ ℂ) ⧸ radical K) →ₗ[ℂ] ℂ :=
  (gram K).liftQ₂ (radical K) (radical K) le_rfl (fun P hP => by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro Q
    change gram K Q P = 0
    rw [← gram_hermitian K hK P Q, (mem_radical_iff_forall K P).mp hP Q, star_zero])

@[simp] theorem quotientGram_mk (K : ι → ι → ℂ) (hK : ∀ a b, star (K a b) = K b a)
    (P Q : ι →₀ ℂ) :
    quotientGram K hK ((radical K).mkQ P) ((radical K).mkQ Q) = gram K P Q := rfl

/-- The quotient Gram form is a positive definite complex inner product. -/
@[instance_reducible]
def quotientCore (K : ι → ι → ℂ) (hK : ∀ a b, star (K a b) = K b a)
    (hpos : ∀ P, 0 ≤ (gram K P P).re) : InnerProductSpace.Core ℂ ((ι →₀ ℂ) ⧸ radical K) where
  inner P Q := quotientGram K hK P Q
  conj_inner_symm P Q := by
    obtain ⟨P, rfl⟩ := (radical K).mkQ_surjective P
    obtain ⟨Q, rfl⟩ := (radical K).mkQ_surjective Q
    exact gram_hermitian K hK Q P
  re_inner_nonneg P := by
    obtain ⟨P, rfl⟩ := (radical K).mkQ_surjective P
    exact hpos P
  add_left P Q R := LinearMap.congr_fun ((quotientGram K hK).map_add P Q) R
  smul_left P Q c := LinearMap.congr_fun ((quotientGram K hK).map_smulₛₗ c P) Q
  definite P hP := by
    obtain ⟨P, rfl⟩ := (radical K).mkQ_surjective P
    exact (Submodule.Quotient.mk_eq_zero (p := radical K)).mpr ((mem_radical_iff K hK hpos P).mpr hP)

/-- A symmetric word insertion acts linearly on the quotient, with no boundedness hypothesis. -/
def quotientAction (K : ι → ι → ℂ) (j : ι → ι)
    (hj : ∀ a b, K (j a) b = K a (j b)) :
    ((ι →₀ ℂ) ⧸ radical K) →ₗ[ℂ] ((ι →₀ ℂ) ⧸ radical K) :=
  (radical K).mapQ (radical K) (action j) fun P hP => by
    change action j P ∈ radical K
    exact (mem_radical_iff_forall K _).mpr fun Q =>
      (gram_action_symm K j hj P Q).trans ((mem_radical_iff_forall K P).mp hP (action j Q))

@[simp] theorem quotientAction_mk (K : ι → ι → ℂ) (j : ι → ι)
    (hj : ∀ a b, K (j a) b = K a (j b)) (P : ι →₀ ℂ) :
    quotientAction K j hj ((radical K).mkQ P) = (radical K).mkQ (action j P) := rfl

/-- Insertion is symmetric for the quotient Gram form. -/
theorem quotientAction_symm (K : ι → ι → ℂ) (hK : ∀ a b, star (K a b) = K b a)
    (j : ι → ι) (hj : ∀ a b, K (j a) b = K a (j b)) (P Q : (ι →₀ ℂ) ⧸ radical K) :
    quotientGram K hK (quotientAction K j hj P) Q =
      quotientGram K hK P (quotientAction K j hj Q) := by
  obtain ⟨P, rfl⟩ := (radical K).mkQ_surjective P
  obtain ⟨Q, rfl⟩ := (radical K).mkQ_surjective Q
  exact gram_action_symm K j hj P Q

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
