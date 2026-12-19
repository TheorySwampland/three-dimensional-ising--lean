module

public import StressTensor.IsingIII.TTT.Wick.Clifford

/-! Oriented Majorana Wick loops. The vertex has scale four, including
the doubled diagonal test, and each edge has scale 32. The sign on the
incoming derivative cancels the sign from differentiating the second
endpoint of a difference. The common loop factor is applied at the end. -/

@[expose] public section
namespace StressTensor.IsingIII.TTT.Wick

/-- One derivative per vertex, on the outgoing leg when m is true. -/
def fermionOut (i : Index) (m : Bool) : Word := if m then [i] else []

def fermionIn (i : Index) (m : Bool) : Word := if m then [] else [i]

/-- Clifford coefficients of the differentiated propagator on a signed edge. -/
def fermionEdge (s : ℤ) (i : Index) (m : Bool) (j : Index) (n : Bool) : Diag :=
  fun r => -edgeJet s (r :: (fermionOut i m ++ fermionIn j n))

/-- The two-vertex cycle, before multiplying by the Majorana loop factor. -/
def fermion2 (a b : Diag) : ℤ :=
  ∑ i : Index, ∑ m : Bool, ∑ j : Index, ∑ n : Bool,
    a i * b j * trace4 i (fermionEdge (-1) i m j n) j (fermionEdge 1 j n i m)

/-- One orientation of the triangle, with the signed displacements in
cyclic order. -/
def fermionLoop (a b c : Diag) (s t u : ℤ) : ℤ :=
  ∑ i : Index, ∑ m : Bool, ∑ j : Index, ∑ n : Bool, ∑ k : Index, ∑ l : Bool,
    a i * b j * c k * trace6 i (fermionEdge s i m j n) j (fermionEdge t j n k l)
      k (fermionEdge u k l i m)

/-- Both orientations of the triangle at the three axial points. -/
def fermion3 (a b c : Diag) : ℤ :=
  fermionLoop a b c (-1) (-1) 2 + fermionLoop a c b (-2) 1 1

end StressTensor.IsingIII.TTT.Wick
