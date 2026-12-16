module

public import UniqueCFT.Entropy.FiniteChain.Sample
public import UniqueCFT.Entropy.WordAncilla

/-! A three-row realization of positive forms. Auxiliary coordinates
belong to disjoint sets, so all mixed matrix coefficients vanish. The
ambient algebra acts by arbitrary three-by-three matrices of diagonal
amplifications of the original algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain

open Amplification
open scoped Classical

structure Panel (H : Type*) where
  row : Fin 3 → Sample H

namespace Panel

variable {H : Type*} (r : Panel H)

abbrev Label := Σ i, (r.row i).Index

instance nonempty_label : Nonempty r.Label :=
  ⟨⟨0, Classical.arbitrary (r.row 0).Index⟩⟩

abbrev Aux := Space r.Label H

abbrev Total := Space (Fin 3) r.Aux

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Each sample is placed into its own summand of the auxiliary space. -/
def embed (i : Fin 3) : r.Aux :=
  ∑ k, put (Sigma.mk i k : r.Label) ((r.row i).vector k)

def vacuum : r.Total := WithLp.toLp 2 r.embed

theorem vacuum_apply (i : Fin 3) : r.vacuum i = r.embed i := rfl

theorem embed_same (i : Fin 3) (k : (r.row i).Index) :
    r.embed i ⟨i,k⟩ = (r.row i).vector k := by
  let π := PiLp.proj 2 (𝕜 := ℂ) (fun _ : r.Label => H) ⟨i,k⟩
  change π (∑ j, put (Sigma.mk i j : r.Label) ((r.row i).vector j)) = _
  rw [map_sum, Finset.sum_eq_single k]
  · exact (put_apply _ _ _).trans (ite_eq_left rfl)
  · intro a _ ha
    change put (Sigma.mk i a : r.Label) ((r.row i).vector a) ⟨i,k⟩ = 0
    rw [put_apply, ite_eq_right]
    exact fun h => ha (eq_of_heq (Sigma.mk.inj h).2).symm
  · simp

theorem embed_other {i j : Fin 3} (hij : i ≠ j) (k : (r.row i).Index) :
    r.embed j ⟨i,k⟩ = 0 := by
  let π := PiLp.proj 2 (𝕜 := ℂ) (fun _ : r.Label => H) ⟨i,k⟩
  change π (∑ a, put (Sigma.mk j a : r.Label) ((r.row j).vector a)) = _
  rw [map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  change put (Sigma.mk j a : r.Label) ((r.row j).vector a) ⟨i,k⟩ = 0
  rw [put_apply, ite_eq_right]
  exact fun h => hij (Sigma.mk.inj h).1

theorem inner_embed (i : Fin 3) (X : H →L[ℂ] H) :
    inner ℂ (r.embed i) (diag r.Label X (r.embed i)) = (r.row i).form X := by
  conv_lhs => lhs; rw [embed]
  rw [sum_inner, Sample.form_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_put_left, diag_apply, embed_same]

theorem inner_other {i j : Fin 3} (hij : i ≠ j) (X : H →L[ℂ] H) :
    inner ℂ (r.embed i) (diag r.Label X (r.embed j)) = 0 := by
  conv_lhs => lhs; rw [embed]
  rw [sum_inner]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [inner_put_left, diag_apply, embed_other r hij, map_zero, inner_zero_right]

variable [CompleteSpace H]

/-- A matrix over the original algebra with a spectator auxiliary index. -/
def algebra (N : VonNeumannAlgebra H) : VonNeumannAlgebra r.Total :=
  ampli (Fin 3) (lift r.Label N)

def block (i j : Fin 3) (X : H →L[ℂ] H) : r.Total →L[ℂ] r.Total :=
  diag (Fin 3) (diag r.Label X) * matrixUnit i j

theorem block_mem {N : VonNeumannAlgebra H} {X : H →L[ℂ] H}
    (i j : Fin 3) (hx : X ∈ N) : r.block i j X ∈ r.algebra N :=
  mul_mem (le_join_left _ _ (diag_mem (Fin 3) (diag_mem r.Label hx)))
    (le_join_right _ _ (matrixUnit_mem i j))

omit [CompleteSpace H] in
theorem block_apply (i j : Fin 3) (X : H →L[ℂ] H) (v : r.Total) :
    r.block i j X v = put i (diag r.Label X (v j)) := by
  rw [block, mul_apply_eq_comp, matrixUnit_apply, diag_put]

omit [CompleteSpace H] in
theorem block_mul (i j k l : Fin 3) (X Y : H →L[ℂ] H) :
    r.block i j X * r.block k l Y =
      if j = k then r.block i l (X * Y) else 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [mul_apply_eq_comp, block_apply, block_apply, put_apply]
  split
  · rw [block_apply]
    rfl
  · rw [map_zero, map_zero]
    rfl

theorem block_star (i j : Fin 3) (X : H →L[ℂ] H) :
    star (r.block i j X) = r.block j i (star X) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    block_apply, block_apply, inner_put_left, inner_put_right, diag_star,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

omit [CompleteSpace H] in
theorem unit_apply (i j : Fin 3) (v : r.Total) : r.block i j 1 v = put i (v j) :=
  (r.block_apply i j 1 v).trans rfl

end Panel
end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain
end
