module

public import NonzeroQFT.CurrentSwitching
public import NonzeroQFT.Griffiths

/-! Finite random currents. Multiplicities are recorded as zero, odd, or
positive even. This retains both the boundary and the entire occupied graph.
The edge weights sum the exponential series in each of these three classes. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

open Classical
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Edges are labelled. Multiple edges and loops are allowed. -/
structure Graph (V E : Type) where
  left : E → V
  right : E → V
  coupling : E → ℝ
  nonneg : ∀ e, 0 ≤ coupling e

abbrev State (E : Type) := E → Fin 3
abbrev Source (V : Type) := V → ZMod 2

def pair (x y : V) : Source V := Current.vertex x + Current.vertex y

def edgeWeight (t : ℝ) (i : Fin 3) : ℝ :=
  ![1, Real.sinh t, Real.cosh t - 1] i

def parity (n : State E) : E → ZMod 2 := fun e => (n e).val

def occupied (n : State E) : Finset E := Finset.univ.filter fun e => n e ≠ 0

omit [DecidableEq E] in
@[simp] theorem mem_occupied {n : State E} {e : E} : e ∈ occupied n ↔ n e ≠ 0 := by
  simp [occupied]

namespace Graph

variable (g : Graph V E)

def source (n : State E) : Source V := Current.boundary g.left g.right (parity n)

def edges (D : Finset V) : Finset E :=
  Finset.univ.filter fun e => g.left e ∈ D ∧ g.right e ∈ D

omit [Fintype V] [DecidableEq E] in
@[simp] theorem mem_edges {D : Finset V} {e : E} :
    e ∈ g.edges D ↔ g.left e ∈ D ∧ g.right e ∈ D := by
  simp [edges]

/-- Outside the induced graph all edge variables are deterministically zero. -/
def weight (D : Finset V) (n : State E) : ℝ :=
  if occupied n ⊆ g.edges D then ∏ e, edgeWeight (g.coupling e) (n e) else 0

def mass (D : Finset V) (p : Source V) (n : State E) : ℝ :=
  if g.source n = p then g.weight D n else 0

def Z (D : Finset V) (p : Source V) : ℝ := ∑ n : State E, g.mass D p n

def corr (D : Finset V) (x y : V) : ℝ := g.Z D (pair x y) / g.Z D 0

/-- An edge subset with odd boundary at precisely the two endpoints.
With equal endpoints the empty subset is allowed. -/
def Linked (U : Finset E) (x y : V) : Prop :=
  ∃ c : E → ZMod 2, (∀ e ∉ U, c e = 0) ∧ Current.boundary g.left g.right c = pair x y

def cluster (U : Finset E) (x : V) : Finset V := Finset.univ.filter (g.Linked U x)

omit [DecidableEq E] in
@[simp] theorem mem_cluster {U : Finset E} {x y : V} :
    y ∈ g.cluster U x ↔ g.Linked U x y := by simp [cluster]

/-- Unnormalized observables of two independent currents. -/
def two (D : Finset V) (p q : Source V) (F : State E → State E → ℝ) : ℝ :=
  ∑ n : State E, ∑ m : State E, g.mass D p n * g.mass D q m * F n m

omit [Fintype V] in
theorem weight_nonneg (D : Finset V) (n : State E) : 0 ≤ g.weight D n := by
  unfold weight
  split
  · apply Finset.prod_nonneg
    intro e _
    generalize n e = i
    fin_cases i
    · exact zero_le_one
    · exact Real.sinh_nonneg_iff.mpr (g.nonneg e)
    · exact sub_nonneg.mpr (Real.one_le_cosh _)
  · exact le_rfl

theorem mass_nonneg (D : Finset V) (p : Source V) (n : State E) :
    0 ≤ g.mass D p n := by
  unfold mass
  split
  · exact g.weight_nonneg D n
  · exact le_rfl

theorem Z_nonneg (D : Finset V) (p : Source V) : 0 ≤ g.Z D p :=
  Finset.sum_nonneg fun n _ => g.mass_nonneg D p n

theorem Z_pos (D : Finset V) : 0 < g.Z D 0 := by
  have hm : g.mass D 0 0 = 1 := by
    have hz : g.source 0 = 0 := by
      ext v
      simp [source, Current.boundary, parity]
    have ho : occupied (0 : State E) = ∅ := by ext; simp
    simp [mass, hz, weight, ho, edgeWeight]
  exact lt_of_lt_of_le (by simp [hm] : 0 < g.mass D 0 0)
    (Finset.single_le_sum (f := g.mass D 0) (fun n _ => g.mass_nonneg D 0 n)
      (Finset.mem_univ 0))

theorem corr_nonneg (D : Finset V) (x y : V) : 0 ≤ g.corr D x y :=
  div_nonneg (g.Z_nonneg _ _) (g.Z_pos D).le

end Graph
end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
end
