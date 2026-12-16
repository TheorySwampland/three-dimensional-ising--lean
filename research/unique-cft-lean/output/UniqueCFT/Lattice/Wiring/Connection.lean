module

public import UniqueCFT.Lattice.Wiring.Limit
public import UniqueCFT.Lattice.Cluster.MonotoneComparison
public import IsingI.Ordinary.Basic
import IsingI.Ordinary.Monotone

/-!
# Wired sign correlations and FK connections

Sum over the four constant sign patterns. Global spin reversal pairs their
weights, so the signed spin under the wiring constraint is exactly the
infinite-field bias. Parallel edges are retained in the directed coupling.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Wiring

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent
open UniqueCFT.Mixing
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The directed Ising coupling of all edge labels lying in D. -/
abbrev couplingOn (g : Graph V E) (D : Finset V) := IsingI.BoxHit.ordinaryCoupling g D

variable (g : Graph V E)

omit [Fintype V] [DecidableEq E] in
theorem couplingOn_nonneg (D : Finset V) (i j : V) : 0 ≤ couplingOn g D i j :=
  IsingI.BoxHit.ordinaryCoupling_nonneg g D i j

omit [DecidableEq E] in
theorem couplingOn_univ : couplingOn g Finset.univ = IsingI.Harnack.coupling g := by
  have he : g.edges Finset.univ = Finset.univ := by ext; simp
  funext i j
  rw [couplingOn, IsingI.BoxHit.ordinaryCoupling, he]
  rfl

omit [DecidableEq E] in
theorem fieldWeight_eq_mass (D : Finset V) :
    g.fieldWeight D 0 1 0 = DSS.mass (couplingOn g D) 0 := by
  funext σ
  rw [Graph.fieldWeight, DSS.mass, DSS.hamiltonian]
  simp only [one_mul, zero_mul, Pi.zero_apply, Finset.sum_const_zero, add_zero]
  apply congrArg Real.exp
  unfold couplingOn IsingI.BoxHit.ordinaryCoupling
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := g.edges D)]
  simp

omit [Fintype V] [DecidableEq V] in
private theorem pattern_iff {U W : Finset V} {x y : V} (hx : x ∈ U) (hy : y ∈ W)
    (σ : V → Bool) (a b : Bool) :
    ((fun i : ↥U => σ i.val) = (fun _ => a) ∧ (fun j : ↥W => σ j.val) = (fun _ => b)) ↔
    fkWired U W σ ∧ σ x = a ∧ σ y = b := by
  constructor
  · rintro ⟨hU, hW⟩
    have hu (u : V) (hu : u ∈ U) : σ u = a := congrFun hU ⟨u, hu⟩
    have hw (w : V) (hw : w ∈ W) : σ w = b := congrFun hW ⟨w, hw⟩
    exact ⟨⟨fun i hi j hj => (hu i hi).trans (hu j hj).symm,
      fun i hi j hj => (hw i hi).trans (hw j hj).symm⟩, hu x hx, hw y hy⟩
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨funext fun i => h.1 i.val i.property x hx, funext fun i => h.2 i.val i.property y hy⟩

private theorem weighted_signs (J : V → V → ℝ) {U W : Finset V} {x y : V}
    (hx : x ∈ U) (hy : y ∈ W) (F : Bool → Bool → ℝ) :
    (∑ σ, DSS.mass J 0 σ * (if fkWired U W σ then F (σ x) (σ y) else 0)) =
      signWeight J U W true true * F true true + signWeight J U W true false * F true false +
      signWeight J U W false true * F false true + signWeight J U W false false * F false false := by
  simp only [signWeight, blockWeight, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr (by ext; simp) fun σ _ => ?_
  simp only [pattern_iff hx hy]
  by_cases hw : fkWired U W σ
  · cases h₁ : σ x <;> cases h₂ : σ y <;> simp [hw]
  · simp [hw]

omit [DecidableEq E] in
theorem spinAvg_pair_eq_wiredCorrelation (D : Finset V) {U W : Finset V} {x y : V}
    (hx : x ∈ U) (hy : y ∈ W) :
    (Graph.spinAvg fun σ => g.fieldWeight D 0 1 0 σ *
        (if fkWired U W σ then DSS.sgn (σ x) * DSS.sgn (σ y) else 0)) /
      fkWiredZ g D (fkWired U W) = wiredCorrelation (couplingOn g D) U W := by
  let J := couplingOn g D
  rw [fkWiredZ, Graph.spinAvg, Graph.spinAvg, div_div_div_cancel_right₀ (by positivity),
    fieldWeight_eq_mass]
  have hp : signWeight J U W false false = signWeight J U W true true :=
    signWeight_flip _ _ _ true true
  have hm : signWeight J U W false true = signWeight J U W true false :=
    signWeight_flip _ _ _ true false
  rw [weighted_signs J hx hy (fun a b => DSS.sgn a * DSS.sgn b),
    weighted_signs J hx hy (fun _ _ => 1), hp, hm, wiredCorrelation, bias]
  simp only [show DSS.sgn true = 1 from rfl, show DSS.sgn false = -1 from rfl]
  generalize signWeight J U W true true = p
  generalize signWeight J U W true false = m
  convert mul_div_mul_left (p - m) (p + m) (by norm_num : (2 : ℝ) ≠ 0) using 1
  congr 1 <;> ring

/-- The Edwards–Sokal connection between the wired blocks equals the
bias of the two free signs. -/
theorem fkWiredConnection_eq_wiredCorrelation (D : Finset V) {U W : Finset V} {x y : V}
    (hx : x ∈ U) (hy : y ∈ W) :
    fkWiredConnection g D U W = wiredCorrelation (couplingOn g D) U W :=
  (fkWiredConnection_eq_wiredPair g D hx hy).trans (spinAvg_pair_eq_wiredCorrelation g D hx hy)

theorem fkConnection_le_wiredCorrelation (D : Finset V) {U W : Finset V} {x y : V}
    (hx : x ∈ U) (hy : y ∈ W) :
    fkConnection g D U W ≤ wiredCorrelation (couplingOn g D) U W :=
  (fkConnection_le_wiredPair g D hx hy).trans_eq (spinAvg_pair_eq_wiredCorrelation g D hx hy)

/-- The connection formula also holds for empty blocks. -/
theorem fkWiredConnection_eq (D U W : Finset V) :
    fkWiredConnection g D U W = wiredCorrelation (couplingOn g D) U W := by
  have hempty (J : V → V → ℝ) (S : Finset V) : wiredCorrelation J S ∅ = 0 := by
    unfold wiredCorrelation bias signWeight
    have he : (fun _ : ↥(∅ : Finset V) => true) = (fun _ => false) := by
      funext x
      exact (Finset.notMem_empty _ x.property).elim
    rw [he, sub_self, zero_div]
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [wiredCorrelation_comm, hempty]
    simp [fkWiredConnection, fkConnects]
  rcases W.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · rw [hempty]
    simp [fkWiredConnection, fkConnects]
  exact fkWiredConnection_eq_wiredCorrelation g D hx hy

end UniqueCFT.Wiring
end
