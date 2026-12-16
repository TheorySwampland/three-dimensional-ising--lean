module

public import UniqueCFT.Entropy.FiniteChain.Relative
public import UniqueCFT.Entropy.FiniteChain.Assembly
public import UniqueCFT.Entropy.FiniteChain.Compression
public import UniqueCFT.Entropy.FiniteChain.Fusion
public import UniqueCFT.Entropy.FiniteChain.Dimension
import Mathlib.Tactic.Linarith

/-!
# From the relative entropy of two matrix averages to the finite chain

The two product references are taken inside the same ambient algebra.
Compressing the second comparison eliminates the already averaged
matrix factor. All three variational integrals are proved finite before
applying the relative entropy identity.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Set MeasureTheory FiniteChain Kosaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B P : VonNeumannAlgebra H} {m n : ℕ} {Ω : H}

private theorem expect_square_nonneg (Ω : H) (X : H →L[ℂ] H) :
    0 ≤ (expect Ω (star X * X)).re := by
  rw [expect_star_mul]
  exact (sq_nonneg _).trans_eq (inner_self_eq_norm_sq (𝕜 := ℂ) (X Ω)).symm

theorem Chart.relative_average_pair (e : Chart A m) (f : Chart B n)
    (hΩ : ‖Ω‖ = 1) (hm : m ≠ 0) (hn : n ≠ 0) (hd : e.spectrum.Diagonal Ω)
    (hab : Apart A B) (hpa : Apart P A) (hpb : Apart P B) :
    let ρ := expect Ω
    let σ := f.average ρ
    let τ := e.average σ
    let N := join (join A B) P
    IntegrableOn (integrand (FiniteChain.score N σ τ)) (Ioi 0) ∧
      relative N σ τ = mutualInfo Ω A P - factorEntropy Ω A + Real.log m := by
  have hi := e.relative_average hΩ hm hd hpa.symm
  have he : EqOn (integrand (FiniteChain.score (join (join A B) P) (f.average (expect Ω))
      (e.average (f.average (expect Ω)))))
      (integrand (FiniteChain.score (join A P) (expect Ω) (e.average (expect Ω)))) (Ioi 0) := by
    intro t ht
    rw [integrand, e.average_commutes f hab, join_comm A B, join_assoc,
      f.score_average _ _ hn (hab.symm.join_right hpb.symm)
        (expect_square_nonneg Ω) (e.average_nonneg _ (expect_square_nonneg Ω)) ht]
    rfl
  exact ⟨hi.1.congr_fun he.symm measurableSet_Ioi, (setIntegral_congr_fun measurableSet_Ioi he).trans
    hi.2⟩

theorem finiteChain_of_relative (hΩ : ‖Ω‖ = 1) (hchain : RelativeChain Ω) :
    FiniteChain Ω := by
  intro A B P ha hb hab hpa hpb
  have : Nontrivial H := ⟨Ω, 0, by intro h; simp [h] at hΩ⟩
  obtain ⟨m, hm, ⟨e₀⟩⟩ := ha
  obtain ⟨n, hn, ⟨f₀⟩⟩ := hb
  have ha : Factor A := ⟨m, hm, ⟨e₀⟩⟩
  have hb : Factor B := ⟨n, hn, ⟨f₀⟩⟩
  obtain ⟨k, hk, ⟨g₀⟩⟩ := ha.join_factor hb hab
  obtain ⟨e, he⟩ := Chart.exists_diagonal_chart Ω e₀
  obtain ⟨f, hf⟩ := Chart.exists_diagonal_chart Ω f₀
  obtain ⟨g, hg⟩ := Chart.exists_diagonal_chart Ω g₀
  have hi := f.relative_average hΩ hn hf (hpb.join_left hab).symm
  have hN : join B (join P A) = join (join A B) P := by
    rw [join_comm P A, ← join_assoc, join_comm B A]
  rw [hN] at hi
  have hj := e.relative_average_pair f hΩ hm hn he hab hpa hpb
  have hl := g.relative_average hΩ hk hg (hpa.join_right hpb).symm
  rw [e.average_fusion f g hm hn hk hab, ← e.average_commutes f hab] at hl
  have hc := hchain e f hm hn ((le_join_left _ _).trans (le_join_left _ _))
    ((le_join_right _ _).trans (le_join_left _ _)) hab hi.1 hj.1 hl.1
  dsimp only at hc hj
  rw [hl.2, hi.2, hj.2, e.join_size f g hm hn hab, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hn)] at hc
  rw [mutual_swap hΩ hab.symm, mutual_eq_entropy hΩ ha hb hab]
  linarith only [hc]

end UniqueCFT.Entropy.PulseWord.Algebra
end
