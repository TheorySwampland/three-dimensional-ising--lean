module

public import UniqueCFT.Entropy.Contact.Scalar
public import UniqueCFT.Lattice.Strip.Window.Box

/-! Empty lattice components cost no information. The variational
localization holds for arbitrary target algebras even if one limiting
open set is empty, so that it has no admissible patch. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Kosaki Matrix Mutual Filter
open scoped Kronecker

variable {I J : Type*} [Fintype I] [Fintype J]
    {ρ : Matrix (I × J) (I × J) ℝ}

theorem product_of_unique_right [Subsingleton J] (h : ρ.trace = 1) : product ρ = ρ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  let : Unique J := ⟨⟨j⟩,fun _ => Subsingleton.elim _ _⟩
  have he : j = l := Subsingleton.elim _ _
  subst l
  simp only [trace,diag_apply,Fintype.sum_prod_type,Fintype.sum_unique] at h
  rw [product,kroneckerMap_apply,traceRight_apply,traceLeft_apply]
  simp only [Fintype.sum_unique]
  change ρ (i,j) (k,j) * (∑ x, ρ (x,j) (x,j)) = _
  exact (congrArg (_ * ·) h).trans (mul_one _)

theorem product_of_unique_left [Subsingleton I] (h : ρ.trace = 1) : product ρ = ρ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  let : Unique I := ⟨⟨i⟩,fun _ => Subsingleton.elim _ _⟩
  have he : i = k := Subsingleton.elim _ _
  subst k
  simp only [trace,diag_apply,Fintype.sum_prod_type,Fintype.sum_unique] at h
  rw [product,kroneckerMap_apply,traceRight_apply,traceLeft_apply]
  simp only [Fintype.sum_unique]
  change (∑ x, ρ (i,x) (i,x)) * ρ (i,j) (i,l) = _
  exact (congrArg (· * _) h).trans (one_mul _)

theorem Pair.product_of_empty (p : Pair) (h : p.first = ∅ ∨ p.second = ∅) (m : ℕ) :
    product (p.joint m) = p.joint m := by
  rcases h with h | h
  · have : Subsingleton (Pattern p.first) := by rw [h]; infer_instance
    exact product_of_unique_left (p.trace_one m)
  · have : Subsingleton (Pattern p.second) := by rw [h]; infer_instance
    exact product_of_unique_right (p.trace_one m)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P : ℕ → Pair} {A B : VonNeumannAlgebra H}

theorem Locates.of_empty (hΩ : ‖Ω‖ = 1)
    (h : ∀ᶠ n in atTop, (P n).first = ∅ ∨ (P n).second = ∅) :
    Locates P Ω A B := by
  intro φ hφ b
  obtain ⟨ψ,hψ,hp⟩ := extraction_of_frequently_atTop (hφ.tendsto_atTop.eventually h).frequently
  refine ⟨ψ,b ∘ ψ,hψ,fun _ => le_rfl,outerTrials_of_product hΩ ?_ ?_ ?_⟩
  · exact fun n => (P (φ (ψ n))).positive _
  · exact fun n => (P (φ (ψ n))).trace_one _
  · exact fun n => (P (φ (ψ n))).product_of_empty (hp n) _

end UniqueCFT.StripWindow
end
