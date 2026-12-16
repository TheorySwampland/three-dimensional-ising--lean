module

public import UniqueCFT.Conformal.Strict.Score
public import UniqueCFT.Conformal.FiniteChain.CornerLog
public import UniqueCFT.Conformal.FiniteChain.Block
public import UniqueCFT.Entropy.FiniteChain.Assembly

/-! An equality of finite-side information gives a common polar
vector for the two nested panel algebras. The reference is the
uniform average, so no strict positivity of the matrix marginal
is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel

open UniqueCFT.Modular UniqueCFT.Modular.Logarithm Amplification Set MeasureTheory
open scoped InnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F Q L N : VonNeumannAlgebra H} {Ω : H} {n : ℕ}
    (r : Panel H)

private theorem mono (h : Q ≤ L) : r.algebra Q ≤ r.algebra L :=
  join_mono (lift_mono _ (lift_mono _ h)) le_rfl

private theorem coefficient (a : Corner (r.algebra N) r.vacuum)
    (hs : (r.row 0).support ≤ (r.row 1).support) (A : H →L[ℂ] H) :
    ⟪edge a 1 0 a.point, copy a 1 A (edge a 1 0 a.point)⟫_ℂ = (r.row 0).form A := by
  rw [copy, a.inner_compress, edge_val a hs, ← mul_apply_eq_comp, r.block_mul,
    ite_eq_left rfl, mul_one, r.inner_block, star_one, one_mul]

private theorem entropy_uniform
    (hΩ : ‖Ω‖ = 1) (e : Chart F n) (hn : n ≠ 0) (hd : e.spectrum.Diagonal Ω)
    (hQ : Apart F Q) (h₀ : (r.row 0).form = expect Ω)
    (h₁ : (r.row 1).form = e.average (expect Ω))
    (hs : (r.row 0).support ≤ (r.row 1).support)
    (a : Corner (r.algebra (join F Q)) r.vacuum) :
    IntegrableOn (gap (standard a.cyclic a.dual) (edge a 1 0 a.point)) (Ioi 0) ∧
      entropy (standard a.cyclic a.dual) (edge a 1 0 a.point) =
        mutualInfo Ω F Q - factorEntropy Ω F + Real.log n := by
  have hi := e.relative_average hΩ hn hd hQ
  have hu : (r.row 0).form 1 = 1 := by
    rw [h₀, expect_apply, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  have hu' := r.unit_entropy (join F Q) a 1 0 _ (edge_val a hs) hu
  rw [h₀,h₁] at hu'
  obtain ⟨_,hgap,he⟩ := hu' hi.1
  exact ⟨hgap, he.trans hi.2⟩

/-- Transport of matrix-tested expectations through common polar
vectors for the uniform reference and for the joint state. -/
theorem coefficient_of_information
    (hΩ : ‖Ω‖ = 1) (e : Chart F n) (hn : n ≠ 0) (hd : e.spectrum.Diagonal Ω)
    (h : Q ≤ L) (hF : Apart F L) (h₀ : (r.row 0).form = expect Ω)
    (h₁ : (r.row 1).form = e.average (expect Ω))
    (hs : (r.row 0).support ≤ (r.row 1).support)
    (a : Corner (r.algebra (join F Q)) r.vacuum) (b : Corner (r.algebra (join F L)) r.vacuum)
    (hi : mutualInfo Ω F Q = mutualInfo Ω F L)
    {A B : H →L[ℂ] H} (ha : A ∈ join F Q) (hb : B ∈ join F L)
    (he : (polar (standard a.cyclic a.dual) (copy a 1 A a.point)).val =
      (polar (standard b.cyclic b.dual) (copy b 1 B b.point)).val) :
    expect Ω A = expect Ω B := by
  obtain ⟨hx,hsx⟩ := r.entropy_uniform hΩ e hn hd (hF.mono le_rfl h) h₀ h₁ hs a
  obtain ⟨hy,hsy⟩ := r.entropy_uniform hΩ e hn hd hF h₀ h₁ hs b
  rw [hi] at hsx
  have hu := r.mono (join_mono (le_refl F) h)
  have hp := a.polar_eq_of_entropy_eq b hu _ _ ((edge_val a hs).trans (edge_val b hs).symm)
    hx hy (hsx.trans hsy.symm)
  have hc := a.coefficient_eq b hu hp (a.mem (r.block_mem 1 1 ha))
    (b.mem (r.block_mem 1 1 hb)) he
  rw [← h₀, ← r.coefficient a hs, ← r.coefficient b hs B]
  exact hc

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel
end
