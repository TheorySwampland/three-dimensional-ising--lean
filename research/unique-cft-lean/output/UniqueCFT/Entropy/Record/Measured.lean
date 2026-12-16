module

public import UniqueCFT.Entropy.Record.Product
public import UniqueCFT.Entropy.Record.Classical
public import UniqueCFT.Entropy.MatrixRecord

/-!
# One quantum endpoint and one measured endpoint

Keep the two upper-shell summation indices distinct in a matrix entry.
The coefficient of each normalized outer product is the overlap of the
two amplitudes before normalization. In a reflected Gibbs state these
overlaps are actual probabilities of an upper and a lower record.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix

variable {M Z E U S : Type*} [Fintype M] [Fintype Z] [Fintype E]
    [Fintype U] [Fintype S]

/-- A single endpoint exchange suffices when the second endpoint is read
in its coordinate basis. Its label can retain the whole record. -/
theorem exists_one_sided_factors {I A : Type*} [Nonempty I] [Nonempty U] [Nonempty S]
    (l : I → A) (H : I → U → S → ℝ) (hp : ∀ i u s, 0 < H i u s)
    (hl : ∀ i j, l i = l j → ∀ u u' s s',
      H i u s * H j u' s' = H i u' s * H j u s') :
    Nonempty (ShellFactors l id H) := by
  refine exists_shellFactors l id H hp hl ?_
  intro i j he u u' s s'
  change i = j at he
  subst j
  exact (hl i i rfl u u' s s').trans (mul_comm _ _)

def pairedLabel (l : M → E) (i : M × Z × Z) : E × Z × Z := (l i.1, i.2)

def pairedWeight (H : M × Z → U → S → ℝ) (s : S) (i : M × Z × Z) : ℝ :=
  ∑ u, H (i.1, i.2.1) u s * H (i.1, i.2.2) u s

namespace ShellFactors

variable {l : M → E} {H : M × Z → U → S → ℝ}
    (F : ShellFactors (fun i => (l i.1, i.2)) id H)

def firstVector (t : E × Z × Z) := F.left (t.1, t.2.1)
def secondVector (t : E × Z × Z) := F.left (t.1, t.2.2)

omit [Fintype M] [Fintype Z] [Fintype E] in
theorem pair_dot_pos [Nonempty U] (t : E × Z × Z) :
    0 < F.firstVector t ⬝ᵥ F.secondVector t :=
  Finset.sum_pos (fun _ _ => mul_pos (F.left_pos _ _) (F.left_pos _ _)) Finset.univ_nonempty

omit [Fintype M] [Fintype Z] [Fintype E] in
theorem pairedWeight_apply [Nonempty U] (i : M × Z × Z) (s : S) (u v : U) :
    pairedWeight H s i *
      (F.firstVector (pairedLabel l i) u * F.secondVector (pairedLabel l i) v /
        (F.firstVector (pairedLabel l i) ⬝ᵥ F.secondVector (pairedLabel l i))) =
      H (i.1,i.2.1) u s * H (i.1,i.2.2) v s := by
  let d (j : M × Z) := F.coeff j * F.right j s
  let k := d (i.1,i.2.1) * d (i.1,i.2.2)
  let a := F.firstVector (pairedLabel l i)
  let b := F.secondVector (pairedLabel l i)
  have he (x y : U) : H (i.1,i.2.1) x s * H (i.1,i.2.2) y s = k * (a x * b y) := by
    rw [F.factor, F.factor]
    unfold k a b d firstVector secondVector pairedLabel
    simp only [id_eq]
    ring
  have hw : pairedWeight H s i = k * (a ⬝ᵥ b) := by
    simp only [pairedWeight, he, dotProduct, Finset.mul_sum]
  rw [hw, he, mul_assoc, mul_div_cancel₀ _ (F.pair_dot_pos _).ne']

/-- The mixed state is an average indexed only by the classical outcome
and the observed strip and shell labels. -/
theorem readRight_shellState [Nonempty U] [DecidableEq S]
    {q : S → E × Z × Z → ℝ}
    (hq : ∀ s, q s = labelMass (pairedWeight H s) (pairedLabel l)) :
    readRight (shellState H) = classicalMatrix q F.firstVector F.secondVector := by
  ext ⟨u,s⟩ ⟨v,t⟩
  rw [readRight_apply, classicalMatrix_apply]
  split
  · rename_i h
    subst t
    let f (i : E × Z × Z) :=
      F.firstVector i u * F.secondVector i v / (F.firstVector i ⬝ᵥ F.secondVector i)
    have he := sum_by_label (pairedWeight H s) (pairedLabel l) f
    simp only [smul_eq_mul] at he
    rw [hq]
    refine Eq.trans ?_ he
    rw [shellState_apply]
    simp only [f, F.pairedWeight_apply, Fintype.sum_prod_type]
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · rfl

end ShellFactors
end UniqueCFT.Entropy.Mutual
end
