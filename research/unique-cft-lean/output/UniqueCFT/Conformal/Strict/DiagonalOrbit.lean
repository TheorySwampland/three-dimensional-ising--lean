module

public import UniqueCFT.Conformal.Strict.DiagonalSupport

/-! Right-orbit witnesses for the averaged diagonal. The matrix
coefficients of a commuting representative on the original vacuum
lie in the joint commutant. They can therefore be applied to the
individual sample vectors on the auxiliary summand. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain

open Amplification
open scoped Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q F : VonNeumannAlgebra H} {Ω : H} {n : ℕ} (e : Chart F n)
    {X f g B : H →L[ℂ] H}

theorem Sample.average_support {s : Sample H} (hn : n ≠ 0)
    (h : s.form = e.average (expect Ω)) :
    s.support = (orbitMap F Ω).range := by
  rw [Sample.support_of_average e hn h]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨i,j⟩,_⟩,rfl⟩
    change ((Real.sqrt n : ℂ)⁻¹) • e.unit j i Ω ∈ (orbitMap F Ω).range
    exact Submodule.smul_mem _ _ ⟨⟨_,e.unit_mem j i⟩,rfl⟩
  · rintro _ ⟨⟨f,hf⟩,rfl⟩
    change f Ω ∈ _
    obtain ⟨a,ha⟩ := e.surjective ⟨f,hf⟩
    have hrep : e.rep a = f := congrArg (fun y : F.toStarSubalgebra => y.val) ha
    rw [← hrep,Matrix.matrix_eq_sum_single a,map_sum,sum_apply]
    apply Submodule.sum_mem
    intro i _
    rw [map_sum,sum_apply]
    apply Submodule.sum_mem
    intro j _
    have hs : Matrix.single i j (a i j) = a i j • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hs,map_smul,smul_apply]
    exact Submodule.smul_mem _ _ ((Sample.pure Ω).unit_mem e hn i j ())

namespace Panel
variable (r : Panel H)

private theorem move_partner (N : VonNeumannAlgebra H) (a : r.Label)
    (hx : X ∈ N.commutant) {v : H} (hv : v ∈ (r.row 1).support) :
    put (1 : Fin 3) (put a (X v)) ∈ rightOrbit (r.algebra N) r.vacuum := by
  obtain ⟨Y,hY,hy⟩ := r.move_span N a hv
  have h := (ampli_apart (Fin 3) (lift_apart r.Label
    (show Apart N.commutant N from le_rfl).symm)).symm
      (diag_mem (Fin 3) (diag_mem r.Label hx))
  refine ⟨_,mul_mem h hY,?_⟩
  rw [mul_apply_eq_comp,hy,diag_put,diag_put]

private theorem move_vector (hn : n ≠ 0) (ha : (r.row 1).form = e.average (expect Ω))
    (hF : Apart F Q) (hg : g ∈ F) (hB : B ∈ Q.commutant) (a : r.Label) :
    put (1 : Fin 3) (put a (g (B Ω))) ∈ rightOrbit (r.algebra (join F Q)) r.vacuum := by
  have he (i j : Fin n) : e.coefficient B i j ∈ (join F Q).commutant := by
    rw [commutant_join]
    exact ⟨e.coefficient_commutes _ _ _,(e.coefficient_mem hF hB i j).1⟩
  have heq : g (B Ω) = ∑ i, ∑ j, e.coefficient B i j ((g * e.unit i j) Ω) := by
    conv_lhs => rw [← e.reconstruct B,sum_apply,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_apply,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_apply_eq_comp,← mul_assoc,← mul_apply_eq_comp,
      VonNeumannAlgebra.mem_commutant_iff.mp (e.coefficient_commutes B i j) _
        (mul_mem hg (e.unit_mem i j))]
  rw [heq,map_sum,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_sum,map_sum]
  apply Submodule.sum_mem
  intro j _
  apply r.move_partner _ _ (he i j)
  rw [Sample.average_support e hn ha]
  exact ⟨⟨_,mul_mem hg (e.unit_mem i j)⟩,rfl⟩

theorem diagonal_rightOrbit (hn : n ≠ 0) (ha : (r.row 1).form = e.average (expect Ω))
    (hF : Apart F Q) (hf : f ∈ F) (hX : X ∈ Q)
    (hB : B ∈ Q.commutant) (hb : X Ω = B Ω) :
    r.block 1 1 (f*X) r.vacuum ∈ rightOrbit (r.algebra (join F Q)) r.vacuum := by
  rw [block_apply,vacuum_apply,embed,map_sum,map_sum]
  apply Submodule.sum_mem
  intro k _
  rw [diag_put]
  have hs := (r.row 1).vector_mem k
  rw [Sample.average_support e hn ha] at hs
  obtain ⟨g,hg⟩ := hs
  change g.val Ω = _ at hg
  have hm : X * g.val = g.val * X :=
    VonNeumannAlgebra.mem_commutant_iff.mp (hF g.property) _ hX
  rw [← hg,mul_apply_eq_comp,← mul_apply_eq_comp X,hm,mul_apply_eq_comp,hb,
    ← mul_apply_eq_comp]
  exact move_vector e r hn ha hF (mul_mem hf g.property) hB _

end Panel
end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain
end
