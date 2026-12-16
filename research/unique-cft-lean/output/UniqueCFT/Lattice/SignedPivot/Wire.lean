module

public import UniqueCFT.Lattice.SignedPivot.Factor
public import UniqueCFT.Lattice.SignedPivot.Walsh
import Mathlib.Tactic.Linarith

/-! Convert the four-terminal even estimate to the original two-block
table without dividing by a terminal separation probability. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent IsingI.Harnack Fusion Mixing

open DSS (sgn)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : Graph V E)

def oriented (a c b d : V) : Table :=
  fun s t r => atom (coupling g) a c b d (signs s r (if r then t else !t))

theorem signed_oriented (a c b d : V) (s t : Bool) :
    8 * signed (oriented g a c b d) s t =
      g.corr Finset.univ a b + sgn t * g.corr Finset.univ a d +
        sgn s * g.corr Finset.univ c b + sgn s * sgn t * g.corr Finset.univ c d := by
  have h₁ := atom_formula g a c b d s true t
  have h₂ := atom_formula g a c b d s false (!t)
  rw [DSS.sgn_neg] at h₂
  simp only [show sgn true = 1 from rfl, show sgn false = -1 from rfl] at h₁ h₂
  simp only [signed, oriented, Bool.false_eq_true, ↓reduceIte]
  linarith only [h₁, h₂]

theorem unsigned_oriented (a c b d : V) (s t : Bool) :
    8 * unsigned (oriented g a c b d) s t =
      1 + sgn s * g.corr Finset.univ a c + sgn t * g.corr Finset.univ b d +
        sgn s * sgn t * four g a c b d := by
  have h₁ := atom_formula g a c b d s true t
  have h₂ := atom_formula g a c b d s false (!t)
  rw [DSS.sgn_neg] at h₂
  simp only [show sgn true = 1 from rfl, show sgn false = -1 from rfl] at h₁ h₂
  simp only [unsigned, oriented, Bool.false_eq_true, ↓reduceIte]
  linarith only [h₁, h₂]

def EvenBound (a c b d : V) (ε : ℝ) : Prop :=
  four g a c b d - g.corr Finset.univ a c * g.corr Finset.univ b d ≤
    ε * (1 - g.corr Finset.univ a c) * (1 - g.corr Finset.univ b d)

theorem bound_of_even {a c b d : V} {ε : ℝ} (h : EvenBound g a c b d ε) :
    Bound (oriented g a c b d) ε :=
  bound_of_four (signed_oriented g a c b d) (unsigned_oriented g a c b d)
    (determinant_le g a c b d) h

variable {U W : Finset V}

theorem bound_of_wire (hd : Disjoint U W) (u : ↥U → Bool) (v : ↥W → Bool)
    {ε : ℝ} (h : EvenBound (wire g U W u v)
      (.inr (true,true)) (.inr (true,false)) (.inr (false,true)) (.inr (false,false)) ε) :
    Bound (table (blockWeight (coupling g) 0 U W) u v) ε := by
  refine (bound_of_even _ h).divide (multiplicity_pos g U W u v) ?_
  intro s t r
  exact wire_atom g hd u v (signs s r (if r then t else !t))

end UniqueCFT.SignedPivot
end
