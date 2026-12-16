module

public import UniqueCFT.Lattice.Cluster.MonotoneBond
import NonGaussianQFT.Current.MarkBasic

/-!
# Wired spin pairs and connection events

A configuration constant along the bonds and within each wired set
has equal terminal spins whenever the sets connect. Otherwise the
translation flipping exactly the components meeting the first set
preserves both constraints and cancels the pair average.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- An XOR-stable constraint has vanishing pair average whenever a
permitted translation changes the sign of precisely one terminal. -/
lemma spinAvg_pair_eq_zero {P : (V → Bool) → Prop} [DecidablePred P] (hp : XorClosed P)
    {x y : V} {δ : V → Bool} (hδ : P δ) (hx : δ x = true) (hy : δ y = false) :
    Graph.spinAvg (fun σ => if P σ then DSS.sgn (σ x) * DSS.sgn (σ y) else 0) = 0 := by
  let F (σ : V → Bool) := if P σ then DSS.sgn (σ x) * DSS.sgn (σ y) else 0
  have he (σ : V → Bool) : F (spinShift δ σ) = -F σ := by
    have h : P (spinXor δ σ) ↔ P σ :=
      ⟨fun h => by simpa only [spinXor_self_left] using hp δ _ hδ h, hp δ σ hδ⟩
    change F (spinXor δ σ) = -F σ
    by_cases hσ : P σ
    · unfold F
      rw [ite_eq_left (h.mpr hσ), ite_eq_left hσ]
      cases h' : σ x <;> cases h'' : σ y <;> simp [spinXor, hx, hy, h', h'', DSS.sgn]
    · simp [F, h, hσ]
  have hsum := Equiv.sum_comp (spinShift δ) F
  simp only [he, Finset.sum_neg_distrib] at hsum
  have hz : ∑ σ, F σ = 0 := by linarith
  exact div_eq_zero_iff.mpr (Or.inl hz)

variable (g : Graph V E)

/-- Alignment propagates along every open connection. -/
lemma fkAligned_eq_of_linked {B : Finset E} {σ : V → Bool} (ha : fkAligned g B σ)
    {x y : V} (hxy : g.Linked B x y) : σ x = σ y := by
  let S := Finset.univ.filter fun v => σ x = σ v
  have he (e : E) (he : e ∈ B) : g.left e ∈ S ↔ g.right e ∈ S := by
    simp [S, ha e he]
  have hy : y ∈ S := g.cluster_min (show x ∈ S by simp [S]) he (g.mem_cluster.mpr hxy)
  exact (Finset.mem_filter.mp hy).2

variable [DecidableEq E]

/-- The wired connection indicator is exactly the conditional terminal
spin pair, multiplied by the unnormalized wired bond mass. -/
lemma fkWiredMass_pair (D : Finset V) {U W : Finset V} {x y : V}
    (hx : x ∈ U) (hy : y ∈ W) (B : Finset E) :
    (if fkConnects g U W B then fkWiredMass g D (fkWired U W) B else 0) =
      fkBond g D B * Graph.spinAvg (fun σ => if fkAligned g B σ then
        (if fkWired U W σ then DSS.sgn (σ x) * DSS.sgn (σ y) else 0) else 0) := by
  rw [show (fun σ => if fkAligned g B σ then
        (if fkWired U W σ then DSS.sgn (σ x) * DSS.sgn (σ y) else 0) else 0) =
      (fun σ => if fkAligned g B σ ∧ fkWired U W σ then
        DSS.sgn (σ x) * DSS.sgn (σ y) else 0) from by
          funext σ; rw [ite_and]]
  split
  next h =>
    obtain ⟨u, hu, w, hw, huw⟩ := h
    unfold fkWiredMass spinFraction
    refine congrArg (_ * ·) (congrArg Graph.spinAvg (funext fun σ => ?_))
    split
    next hc =>
      rw [hc.2.1 x hx u hu, hc.2.2 y hy w hw,
        fkAligned_eq_of_linked g hc.1 huw, DSS.sgn_sq]
    next => rfl
  next h =>
    let δ (v : V) := decide (v ∈ g.reached B U)
    have hU (u : V) (hu : u ∈ U) : δ u = true :=
      decide_eq_true (g.subset_reached B U hu)
    have hW (w : V) (hw : w ∈ W) : δ w = false := by
      apply decide_eq_false
      intro hw'
      obtain ⟨u, hu, huw⟩ := g.mem_reached.mp hw'
      exact h ⟨u, hu, w, hw, g.mem_cluster.mp huw⟩
    have hδ : fkAligned g B δ ∧ fkWired U W δ := by
      refine ⟨fun e he => ?_, fun u hu v hv => (hU u hu).trans (hU v hv).symm,
        fun u hu v hv => (hW u hu).trans (hW v hv).symm⟩
      simp only [δ, g.reached_closed U he]
    symm
    apply mul_eq_zero_of_right
    exact spinAvg_pair_eq_zero ((fkAligned_xorClosed g B).and (fkWired_xorClosed U W))
      hδ (hU x hx) (hW y hy)

end UniqueCFT.Mixing

end
