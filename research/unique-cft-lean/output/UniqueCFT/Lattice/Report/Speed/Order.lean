module

public import UniqueCFT.Lattice.Report.LocalRing
public import Mathlib.Algebra.Order.Group.PiLex

/-! The order on an individual finite buffer comes from one
translation-invariant order of all lattice sites. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open QFTModel.Ising3D
open scoped Classical

def ordinal (i : Site) : Lex (Fin 3 → ℤ) := toLex i

def rank (S : Finset Site) (i : Site) : ℕ := (S.filter (fun j => ordinal j < ordinal i)).card

variable {S : Finset Site} {i j : Site}

theorem rank_strict (hi : i ∈ S) (h : ordinal i < ordinal j) : rank S i < rank S j := by
  apply Finset.card_lt_card
  refine ⟨fun k hk => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.trans h⟩,?_⟩
  intro h'
  exact (lt_irrefl _) (Finset.mem_filter.mp (h' (Finset.mem_filter.mpr ⟨hi,h⟩))).2

theorem rank_injective (hi : i ∈ S) (hj : j ∈ S) (h : rank S i = rank S j) : i = j := by
  rcases lt_trichotomy (ordinal i) (ordinal j) with hl|he|hg
  · exact False.elim ((rank_strict hi hl).ne h)
  · exact toLex.injective he
  · exact False.elim ((rank_strict hj hg).ne h.symm)

theorem rank_iff (hi : i ∈ S) (hj : j ∈ S) :
    rank S i < rank S j ↔ ordinal i < ordinal j := by
  refine ⟨fun h => ?_,rank_strict hi⟩
  rcases lt_trichotomy (ordinal i) (ordinal j) with hl|he|hg
  · exact hl
  · have : i = j := toLex.injective he
    exact (h.ne (congrArg (rank S) this)).elim
  · exact (h.not_ge (rank_strict hj hg).le).elim

theorem ordinal_add (i j : Site) : ordinal (j+i) < ordinal i ↔ ordinal j < 0 := by
  change ordinal j + ordinal i < ordinal i ↔ _
  rw [add_lt_iff_neg_right]

end UniqueCFT.Report.Radial
end
