module

public import UniqueCFT.Conformal.Domain.Split
public import UniqueCFT.Conformal.Domain.Triple

/-! A single signed modular tail on a Tomita graph yields an exponential
interior estimate throughout the associated three-variable tube. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Set Complex
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- One-sided spectral estimate for the pair (AΩ, A*Ω). The set of pairs
can be the Tomita graph for either algebra. -/
structure EdgeBound (T : ℕ → E →L[ℂ] E) (D : Set (E × E)) : Prop where
  bound : ∀ p ∈ D, ∀ n : ℕ, ‖T n p.1‖ ≤ ‖p.2‖ * Real.exp (-(π * 16^n))

/-- The real translations of the pair that fit inside a specified graph. -/
def EdgeBox (D : Set (E × E)) (F G : ℂ → ℂ → ℂ → E) (d R : ℝ) : Prop :=
  ∃ J K N : Interval d R, ∀ a ∈ Ioo J.left J.right, ∀ b ∈ Ioo K.left K.right,
    ∀ c ∈ Ioo N.left N.right, (F a b c, G a b c) ∈ D

variable {T : ℕ → E →L[ℂ] E} {D : Set (E × E)} {F G : ℂ → ℂ → ℂ → E} {B d R u : ℝ}

theorem EdgeBound.box (h : EdgeBound T D) (hg : TubeBound G B)
    (he : EdgeBox D F G d R) (n : ℕ) :
    BoxDecay (fun z w v => T n (F z w v)) B (π * 16^n) d R := by
  obtain ⟨J, K, N, hbox⟩ := he
  refine ⟨J, K, N, ?_⟩
  intro a ha b hb c hc
  have hb' : ‖G a b c‖ ≤ B := (hg.first b c).bound a (by simp)
  exact (h.bound _ (hbox a ha b hb c hc) n).trans
    (mul_le_mul_of_nonneg_right hb' (Real.exp_pos _).le)

theorem EdgeBound.tube (h : EdgeBound T D) (hc : ∀ n x, ‖T n x‖ ≤ ‖x‖)
    (hf : TubeBound F B) (hg : TubeBound G B)
    (he : EdgeBox D F G d R) (hd : 0 < d) (hR : 0 < R) (hu : 0 < u) (hu' : u ≤ 1)
    (n : ℕ) :
    ‖T n (F (vertical u) (vertical u) (vertical u))‖ ≤
      B * Real.exp (-(π * (intervalRate d R)^3 * u^3 * 16^n)) := by
  refine ((hf.map (T n) (hc n)).decay (h.box hg he n) hd hR hu hu' (by positivity)).trans_eq ?_
  rw [show π * (16 : ℝ)^n * (intervalRate d R)^3 * u^3 =
      π * (intervalRate d R)^3 * u^3 * 16^n by ring]

end UniqueCFT.Diamond.Domain
end
