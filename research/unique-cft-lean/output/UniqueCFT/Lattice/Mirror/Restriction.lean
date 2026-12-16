module

public import UniqueCFT.Lattice.Mirror.Agreement
public import UniqueCFT.Lattice.Mixing.Crossing

/-! Restriction to surviving endpoints, including the case when a
single-site patch has been deleted by the exposed components. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

open Mixing
open scoped Classical

variable {U W D T : Finset V}

omit [DecidableEq E] in
private theorem linked_mem (g : Graph V E) {B : Finset E} (hb : B ⊆ g.edges D)
    {x y : V} (hxy : x ≠ y) (h : g.Linked B x y) : x ∈ D := by
  by_contra hx
  have hs : g.cluster B x ⊆ {x} := by
    refine g.cluster_min (Finset.mem_singleton_self _) fun e he => ?_
    obtain ⟨hl, hr⟩ := g.mem_edges.mp (hb he)
    have hl' : g.left e ≠ x := fun he => hx (he ▸ hl)
    have hr' : g.right e ≠ x := fun he => hx (he ▸ hr)
    simp [hl', hr']
  exact hxy (Finset.mem_singleton.mp (hs (g.mem_cluster.mpr h))).symm

/-- For disjoint terminals, clipping them to any superset of the domain
does not change the FK crossing event. -/
theorem fk_clip (g : Graph V E) (hd : Disjoint U W) (ht : T ⊆ D) :
    fkConnection g T U W = fkConnection g T (U ∩ D) (W ∩ D) := by
  unfold fkConnection
  refine congrArg (· / g.Z T 0) (Finset.sum_congr rfl fun B hB => ?_)
  have hb := (Finset.mem_powerset.mp hB).trans (g.edges_mono ht)
  have he : fkConnects g U W B ↔ fkConnects g (U ∩ D) (W ∩ D) B := by
    constructor
    · rintro ⟨x, hx, y, hy, h⟩
      have hxy : x ≠ y := fun e => Finset.disjoint_left.mp hd hx (e.symm ▸ hy)
      exact ⟨x, Finset.mem_inter.mpr ⟨hx, linked_mem g hb hxy h⟩, y,
        Finset.mem_inter.mpr ⟨hy, linked_mem g hb hxy.symm h.symm⟩, h⟩
    · rintro ⟨x, hx, y, hy, h⟩
      exact ⟨x, (Finset.mem_inter.mp hx).1, y, (Finset.mem_inter.mp hy).1, h⟩
  simp only [he]

theorem replicaCross_clip (g : Graph V E) (D : Finset V) (hd : Disjoint U W) :
    replicaCross g D U W = replicaCross g D (U ∩ D) (W ∩ D) := by
  unfold replicaCross
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [crossingMass, crossingMass, fk_clip _ hd Finset.sdiff_subset]

/-- The two-replica estimate with arbitrary disjoint terminals. A terminal
with no surviving vertex makes both sides vanish. -/
theorem replicaCross_le_clipped (g : Graph V E) (D : Finset V) (hd : Disjoint U W) :
    replicaCross g D U W ≤ 2 * fkWiredConnection g D (U ∩ D) (W ∩ D) := by
  rw [replicaCross_clip _ D hd]
  rcases (U ∩ D).eq_empty_or_nonempty with he | hu
  · simp [he, replicaCross, conv, crossingMass, fkConnection, fkConnects, fkWiredConnection]
  rcases (W ∩ D).eq_empty_or_nonempty with he | hw
  · simp [he, replicaCross, conv, crossingMass, fkConnection, fkConnects, fkWiredConnection]
  refine (replicaCross_le_wired g D hu hw
    (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans ?_
  have hx := fkWiredConnection_nonneg g D (U ∩ D) (W ∩ D)
  exact div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _))

variable (M : FoldedGraph V E)

/-- On an open-side domain the full and half Gibbs weights coincide.
Fourier inversion uses the equality of all source partition functions. -/
theorem half_weight (hd : D ⊆ M.side) :
    M.half.fieldWeight D 0 1 0 = M.full.fieldWeight D 0 1 0 := by
  rw [← weight_eq, ← weight_eq]
  funext σ
  have he := (M.half.exp_action_mul_character_eq_sum D 0 σ).trans
    ((Finset.sum_congr rfl fun t _ => congrArg (· * spinCharacter t σ) (M.inner D hd (0 + t))).trans
      (M.full.exp_action_mul_character_eq_sum D 0 σ).symm)
  simpa only [spinCharacter, Pi.zero_apply, ZMod.val_zero, FiniteSpin.monomial, pow_zero,
    Finset.prod_const_one, mul_one, weight] using he

theorem half_wired (hd : D ⊆ M.side) (U W : Finset V) :
    fkWiredConnection M.half D U W = fkWiredConnection M.full D U W := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [fkWiredConnection, fkConnects]
  rcases W.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp [fkWiredConnection, fkConnects]
  rw [fkWiredConnection_eq_wiredPair _ _ hx hy, fkWiredConnection_eq_wiredPair _ _ hx hy,
    fkWiredZ, fkWiredZ, half_weight M hd]

/-- A wired estimate on the original graph, restricted to the surviving
sites of each terminal, gives the folded disagreement bound. -/
theorem disagree_le_of_wired (hm : Splits M) {i j : V} (hi : i ∈ M.side) (hj : j ∈ M.side)
    (Z : Finset V) (hd : Disjoint U W) (hloss : agree M M.plane Z ≤ 1 / 2) {C : ℝ} (hc : 0 ≤ C)
    (hpatch : ∀ A ⊆ M.side, Disjoint A Z →
      let T := M.side \ A
      fkWiredConnection M.full T (U ∩ T) (W ∩ T) ≤ C * M.full.domainCorr i j T) :
    disagree M U W ≤ 4 * C * (M.pairValue i j - M.pairValue i (M.flip j)) := by
  rw [show 4 * C = 2 * (2 * C) by ring]
  apply disagree_le_difference M hm hi hj Z U W hloss (by positivity)
  intro A hA ha
  refine (replicaCross_le_clipped M.half (M.side \ A) hd).trans ?_
  rw [half_wired M Finset.sdiff_subset, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hpatch A hA ha) (by norm_num)

end UniqueCFT.Mirror
end
