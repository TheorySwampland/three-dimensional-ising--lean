module

public import UniqueCFT.Lattice.Cluster.MonotoneComparison
import IsingI.PositiveCurrent.Zero

/-!
# Changing the endpoint sets

Both the free and the separately wired connection probabilities increase
when either endpoint set is enlarged. At singleton endpoints both reduce
to the Ising two-point function.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent

variable {V E : Type} (g : Graph V E)
variable {U U' W W' : Finset V}

lemma fkWired_antitone (hu : U ⊆ U') (hw : W ⊆ W') (σ : V → Bool)
    (h : fkWired U' W' σ) : fkWired U W σ :=
  ⟨fun x hx y hy => h.1 x (hu hx) y (hu hy),
    fun x hx y hy => h.2 x (hw hx) y (hw hy)⟩

lemma fkWired_singleton [DecidableEq V] (x y : V) :
    fkWired ({x} : Finset V) {y} = fun _ => True := by
  funext σ
  simp [fkWired]

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
lemma fkConnects_endpoints (hu : U ⊆ U') (hw : W ⊆ W') {B : Finset E}
    (h : fkConnects g U W B) : fkConnects g U' W' B := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨x, hu hx, y, hw hy, hxy⟩

lemma fkConnection_endpoints (D : Finset V) (hu : U ⊆ U') (hw : W ⊆ W') :
    fkConnection g D U W ≤ fkConnection g D U' W' := by
  apply div_le_div_of_nonneg_right _ (g.Z_pos D).le
  refine Finset.sum_le_sum fun B _ => ?_
  by_cases h : fkConnects g U W B
  · rw [ite_eq_left h, ite_eq_left (fkConnects_endpoints g hu hw h)]
  · rw [ite_eq_right h]
    split
    · exact fkMass_nonneg g D B
    · exact le_rfl

lemma fkWiredConnection_endpoints (D : Finset V) (hu : U ⊆ U') (hw : W ⊆ W') :
    fkWiredConnection g D U W ≤ fkWiredConnection g D U' W' := by
  refine (fkConnection_test_mono g (Finset.Subset.refl D) (fkWired_xorClosed U W)
    (fkWired_xorClosed U' W') (fkWired_antitone hu hw) (fkWired_nonempty U' W') U W).trans ?_
  apply div_le_div_of_nonneg_right _ (fkWiredZ_pos g D (fkWired_nonempty U' W')).le
  refine Finset.sum_le_sum fun B _ => ?_
  by_cases h : fkConnects g U W B
  · rw [ite_eq_left h, ite_eq_left (fkConnects_endpoints g hu hw h)]
  · rw [ite_eq_right h]
    split
    · exact fkWiredMass_nonneg g D _ B
    · exact le_rfl

lemma fkWiredConnection_singleton (D : Finset V) (x y : V) :
    fkWiredConnection g D {x} {y} = g.corr D x y := by
  rw [fkWiredConnection_eq_wiredPair g D (Finset.mem_singleton_self x)
    (Finset.mem_singleton_self y), fkWired_singleton, fkWiredZ_free,
    g.corr_eq_expectation, ← g.Z_div_eq_expectation, ← g.zeroMonomial 0]
  simp only [ite_true, FiniteSpin.monomial_add, monomial_single, DSS.sgn,
    FiniteSpin.sign]

/-- Exact free FK representation of the spin pair, including coincident
vertices and vertices outside the chosen domain. -/
lemma fkConnection_singleton (D : Finset V) (x y : V) :
    fkConnection g D {x} {y} = g.corr D x y := by
  rw [← fkWiredConnection_singleton]
  simp only [fkConnection, fkWiredConnection, fkWired_singleton, fkWiredMass_free,
    fkWiredZ_free]

lemma corr_le_fkConnection (D : Finset V) {x y : V} (hx : x ∈ U) (hy : y ∈ W) :
    g.corr D x y ≤ fkConnection g D U W := by
  rw [← fkConnection_singleton]
  exact fkConnection_endpoints g D (Finset.singleton_subset_iff.mpr hx)
    (Finset.singleton_subset_iff.mpr hy)

/-- Union bound over pairs of possible terminal sites. -/
lemma fkConnection_le_sum_corr (D U W : Finset V) :
    fkConnection g D U W ≤ ∑ x ∈ U, ∑ y ∈ W, g.corr D x y := by
  simp only [← fkConnection_singleton, fkConnection, div_eq_mul_inv, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (g.Z_pos D).le)
  conv_rhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := U)]
  refine Finset.sum_le_sum fun B _ => ?_
  let F (x y : V) : ℝ := if fkConnects g {x} {y} B then fkMass g D B else 0
  have hn (x y : V) : 0 ≤ F x y := by
    unfold F
    split
    · exact fkMass_nonneg g D B
    · exact le_rfl
  change _ ≤ ∑ x ∈ U, ∑ y ∈ W, F x y
  split
  · next h =>
    obtain ⟨x, hx, y, hy, hxy⟩ := h
    have hsingle : fkConnects g {x} {y} B :=
      ⟨x, Finset.mem_singleton_self _, y, Finset.mem_singleton_self _, hxy⟩
    calc
      _ = F x y := (ite_eq_left hsingle).symm
      _ ≤ ∑ z ∈ W, F x z := Finset.single_le_sum (fun z _ => hn x z) hy
      _ ≤ ∑ u ∈ U, ∑ z ∈ W, F u z := Finset.single_le_sum
        (fun u _ => Finset.sum_nonneg fun z _ => hn u z) hx
  · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hn x y

end UniqueCFT.Mixing

end
