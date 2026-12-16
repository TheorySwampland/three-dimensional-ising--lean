module

public import UniqueCFT.Analysis.Rigidity.Arc.Homogeneous
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! Polynomial equations for the pairing and its dependence
coefficients. The entries of the residual and of its derivative
belong to the coefficient ring. All unknowns are scalar variables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open MvPolynomial

variable {R S σ : Type} [CommRing R] [CommRing S]

theorem Word.map_term {m : ℕ} (u : R →+* S) (f : σ → R) (h : R) (p : Word σ m) :
    u (Word.term f h p) = Word.term (u ∘ f) (u h) p := by
  rw [Word.term,Word.term,map_mul,map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  cases p.2 j <;> rfl

/-- One variable for each pairing entry, then the coefficients
of one word relation for each ordered pair. -/
abbrev Unknown (n : σ × σ → ℕ) :=
  (σ × σ) ⊕ (Σ p : σ × σ, Word σ (n p))

namespace System

variable [Fintype σ] {n : σ × σ → ℕ}

def skew (D g : σ → σ → R) (p : σ × σ) :=
  (∑ l, g p.1 l * D l p.2) - ∑ l, g p.2 l * D l p.1

def pairing (x : Unknown n → R) (i j : σ) : R := x (.inl (i,j))

def polynomial (f : σ → R) (D : σ → σ → R) (n : σ × σ → ℕ)
    (p : σ × σ) : MvPolynomial (Unknown n) R :=
  let h := skew (fun i j => C (D i j)) (pairing X) p
  (∑ w : Word σ (n p), X (.inr ⟨p,w⟩) * Word.term (C ∘ f) h w) - h^(n p+1)

theorem eval (u : R →+* S) (x : Unknown n → S) (f : σ → R) (D : σ → σ → R)
    (p : σ × σ) :
    eval₂Hom u x (polynomial f D n p) =
      let h := skew (fun i j => u (D i j)) (pairing x) p
      (∑ w : Word σ (n p), x (.inr ⟨p,w⟩) * Word.term (u ∘ f) h w) - h^(n p+1) := by
  have he : eval₂Hom u x ∘ C ∘ f = u ∘ f := funext fun _ => eval₂Hom_C _ _ _
  simp only [polynomial,map_sub,map_sum,map_mul,map_pow,Word.map_term,he,
    skew,pairing,eval₂Hom_C,eval₂Hom_X']

theorem encode (u : R →+* S) (f : σ → R) (D : σ → σ → R)
    (g : σ → σ → S)
    (hd : ∀ i j, Dependent (u ∘ f)
      ((∑ l, g i l * u (D l j)) - ∑ l, g j l * u (D l i))) :
    ∃ (n : σ × σ → ℕ) (x : Unknown n → S), pairing x = g ∧
      ∀ p, eval₂Hom u x (polynomial f D n p) = 0 := by
  have h (p : σ × σ) := dependent_iff_word.mp (hd p.1 p.2)
  choose n a ha using h
  let x : Unknown n → S := Sum.elim (fun p => g p.1 p.2) (fun t => a t.1 t.2)
  refine ⟨n,x,rfl,fun p => ?_⟩
  rw [eval]
  exact sub_eq_zero.mpr (ha p)

theorem decode (u : R →+* S) (f : σ → R) (D : σ → σ → R)
    (x : Unknown n → S) (he : ∀ p, eval₂Hom u x (polynomial f D n p) = 0) :
    ∀ i j, Dependent (u ∘ f)
      ((∑ l, pairing x i l * u (D l j)) - ∑ l, pairing x j l * u (D l i)) := by
  intro i j
  specialize he (i,j)
  rw [eval] at he
  exact dependent_iff_word.mpr ⟨n (i,j),fun w => x (.inr ⟨(i,j),w⟩),sub_eq_zero.mp he⟩

end System
end UniqueCFT.Rigidity.Arc
end
