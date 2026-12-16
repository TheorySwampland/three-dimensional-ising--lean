module

public import UniqueCFT.Entropy.Planar.Split.Row

/-! Scalarity of the joint corner. The relation is indexed by one
window reading and one annular row. Every generator sends a row into
another such row, or into zero, except for the corner projection itself.
For that generator the scalar compression hypothesis applies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.SplitRows

open PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : VonNeumannAlgebra H} {R : Operators H} {P Q B : Op H} {u : CountableUnits S}

private def relation (R : Operators H) (Q B : Op H) (u : CountableUnits S) :
    Submodule ℂ (Double.Space H) where
  carrier := {v | ∀ x ∈ R, ∀ k, B (row Q u x k (Double.proj true v)) =
    row Q u x k (Double.proj false v)}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw x hx k
    simp only [map_add]
    rw [hv x hx k, hw x hx k]
  smul_mem' := by
    intro z v hv x hx k
    simp only [map_smul]
    rw [hv x hx k]

private theorem relation_closed (R : Operators H) (Q B : Op H) (u : CountableUnits S) :
    IsClosed (relation R Q B u : Set (Double.Space H)) := by
  change IsClosed {v : Double.Space H | ∀ x ∈ R, ∀ k,
    B (row Q u x k (Double.proj true v)) = row Q u x k (Double.proj false v)}
  simp only [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun k =>
    isClosed_eq (B.continuous.comp ((row Q u x k).continuous.comp
      (Double.proj true).continuous))
      ((row Q u x k).continuous.comp (Double.proj false).continuous)

variable (h : SplitRows R P Q u)
include h

private theorem relation_corner (hb : Commute B Q)
    {v : Double.Space H} (hv : v ∈ relation R Q B u) :
    Double.diag Q v ∈ relation R Q B u := by
  intro a ha k
  rw [Double.proj_diag,Double.proj_diag]
  have hc := hv 1 h.one 0
  rw [h.row_one] at hc
  have he : Q (B (Double.proj true v)) = Q (Double.proj false v) :=
    (DFunLike.congr_fun hb.symm.eq _).trans hc
  change (B * (row Q u a k * Q)) (Double.proj true v) =
    (row Q u a k * Q) (Double.proj false v)
  rw [(h.row_corner ha k hb).eq]
  exact congrArg (row Q u a k) he

private theorem relation_invariant (hb : Commute B Q) :
    ∀ T ∈ family R P Q u, ∀ v ∈ relation R Q B u, Double.diag T v ∈ relation R Q B u := by
  intro T hT v hv
  by_cases ht : T = Q
  · subst T
    exact h.relation_corner hb hv
  intro a ha k
  rw [Double.proj_diag,Double.proj_diag]
  change B ((row Q u a k * T) (Double.proj true v)) =
    (row Q u a k * T) (Double.proj false v)
  rcases h.row_generator ha k hT ht with he | ⟨b,hb',l,he⟩
  · simp [he]
  rw [he]
  exact hv b hb' l

theorem minimal : MinimalCorner Q (factor R P Q u) := by
  intro B hb T hT
  apply ContinuousLinearMap.ext
  intro z
  have hv : Double.pair (Q z) (Q (B z)) ∈ relation R Q B u :=
    fun x hx k => DFunLike.congr_fun (h.row_corner hx k hb).eq z
  have he := preserve_relation_star h.star_family (relation_closed R Q B u)
    (h.relation_invariant hb) hT _ hv 1 h.one 0
  rw [h.row_one, Double.proj_diag, Double.proj_diag] at he
  exact he

end UniqueCFT.Entropy.Planar.SplitRows
end
