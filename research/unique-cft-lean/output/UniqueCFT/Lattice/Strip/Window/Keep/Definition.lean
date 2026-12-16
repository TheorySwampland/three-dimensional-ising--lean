module

public import UniqueCFT.Lattice.Strip.Window.Model
public import UniqueCFT.Entropy.PlaneRestriction
public import UniqueCFT.Entropy.MatrixTraceRestriction

/-! The retained trial matrices in an enlarged pair of plane regions.
The newly included sites are acted on by the identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Keep

open Entropy Entropy.Mutual Matrix
open scoped Kronecker

abbrev Index (p : Pair) := Pattern p.first × Pattern p.second
abbrev Table (p : Pair) := Matrix (Index p) (Index p) ℝ

variable {p q : Pair}

def lift (ha : p.first ⊆ q.first) (hb : p.second ⊆ q.second) (X : Table p) : Table q :=
  let e := regroup (subsetSplit ha) (subsetSplit hb)
  Matrix.reindex e.symm e.symm (X ⊗ₖ (1 : Matrix
    (Pattern (q.first \ p.first) × Pattern (q.second \ p.second))
    (Pattern (q.first \ p.first) × Pattern (q.second \ p.second)) ℝ))

def tests {P Q : ℕ → Pair} (ha : ∀ n, (P n).first ⊆ (Q n).first)
    (hb : ∀ n, (P n).second ⊆ (Q n).second) (n : ℕ) (Y : Table (Q n)) : Prop :=
  ∃ X : Table (P n), lift (ha n) (hb n) X = Y

end UniqueCFT.StripWindow.Keep
end
