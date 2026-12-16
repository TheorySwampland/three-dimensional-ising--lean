module

public import UniqueCFT.Lattice.Erasure.SignedArm
import IsingI.PositiveCurrent.Independent

/-!
# Closed exits of an exposed agreement cluster

All couplings crossing from the disclosed vertices into the remaining
agreement sector contribute their closed-edge factor. Grouping the
factors by their remaining endpoint produces an interlayer field.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
open UniqueCFT.Mixing UniqueCFT.Mirror
open IsingI.Harnack (coupling)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- Total coupling from v to the removed set R, in both orientations. -/
def exitStrength (R : Finset V) (v : V) :=
  ∑ w ∈ R, (coupling g v w + coupling g w v)

omit [Fintype V] [DecidableEq E] in
theorem exitStrength_nonneg (R : Finset V) : 0 ≤ exitStrength g R := fun v =>
  Finset.sum_nonneg fun w _ => add_nonneg (IsingI.Harnack.coupling_nonneg g v w)
    (IsingI.Harnack.coupling_nonneg g w v)

omit [Fintype V] [DecidableEq E] in
private theorem oriented_sum (R U : Finset V) :
    (∑ v ∈ U, ∑ w ∈ R, coupling g v w) =
      ∑ e, if g.left e ∈ U ∧ g.right e ∈ R then g.coupling e else 0 := by
  unfold coupling
  simp_rw [Finset.sum_comm (s := R) (t := Finset.univ)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero]
  by_cases hl : g.left e ∈ U <;> by_cases hr : g.right e ∈ R <;> simp [hl, hr]

omit [Fintype V] in
theorem exitStrength_sum {R U : Finset V} (hd : Disjoint R U) :
    (∑ v ∈ U, exitStrength g R v) =
      ∑ e ∈ g.edges (R ∪ U) \ (g.edges R ∪ g.edges U), g.coupling e := by
  simp only [exitStrength, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := U) (t := R) (f := fun v w => coupling g w v),
    oriented_sum, oriented_sum, ← Finset.sum_add_distrib]
  have h (F : Finset E) : (∑ e ∈ F, g.coupling e) = ∑ e, if e ∈ F then g.coupling e else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [h]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hl : g.left e ∈ R → g.left e ∉ U := fun h => Finset.disjoint_left.mp hd h
  have hr : g.right e ∈ R → g.right e ∉ U := fun h => Finset.disjoint_left.mp hd h
  simp only [Finset.mem_sdiff, Finset.mem_union, Graph.mem_edges]
  by_cases h₁ : g.left e ∈ R <;> by_cases h₂ : g.left e ∈ U <;>
    by_cases h₃ : g.right e ∈ R <;> by_cases h₄ : g.right e ∈ U <;>
      simp_all

omit [Fintype V] in
theorem fkBond_split {R U : Finset V} (hd : Disjoint R U) {B C : Finset E}
    (hb : B ⊆ g.edges R) (hc : C ⊆ g.edges U) :
    fkBond (doubled g) (R ∪ U) (B ∪ C) =
      Real.exp (-2 * ∑ v ∈ U, exitStrength g R v) *
        (fkBond (doubled g) R B * fkBond (doubled g) U C) := by
  have hs := g.edges_disjoint hd
  have hsub : g.edges R ∪ g.edges U ⊆ g.edges (R ∪ U) :=
    Finset.union_subset (g.edges_mono Finset.subset_union_left)
      (g.edges_mono Finset.subset_union_right)
  have he (S : Finset V) : (doubled g).edges S = g.edges S := rfl
  simp only [fkBond, he]
  rw [← Finset.prod_sdiff hsub, Finset.prod_union hs, exitStrength_sum g hd,
    Finset.mul_sum, Real.exp_sum]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl ?_)
    (congrArg₂ (· * ·) (Finset.prod_congr rfl ?_) (Finset.prod_congr rfl ?_))
  · intro e h
    have hn := (Finset.mem_sdiff.mp h).2
    have hne : e ∉ B ∪ C := fun t => hn (Finset.union_subset_union hb hc t)
    simp only [hne, ↓reduceIte, doubled, neg_mul]
  · intro e h
    have hn : e ∉ C := fun t => Finset.disjoint_left.mp hs h (hc t)
    simp [hn]
  · intro e h
    have hn : e ∉ B := fun t => Finset.disjoint_right.mp hs h (hb t)
    simp [hn]

theorem aligned_split {R U A : Finset V} (hd : Disjoint R U) (ha : A ⊆ R)
    {B C : Finset E} (hb : B ⊆ g.edges R) (hc : C ⊆ g.edges U) (η : V → Bool) :
    spinFraction (fun σ => fkAligned g (B ∪ C) σ ∧ colors A η σ) =
      spinFraction (fun σ => fkAligned g B σ ∧ colors A η σ) * spinFraction (fkAligned g C) := by
  let F (σ : V → Bool) : ℝ := @ite ℝ (fkAligned g B σ ∧ colors A η σ) (Classical.propDecidable _) 1 0
  let H (σ : V → Bool) : ℝ := if fkAligned g C σ then 1 else 0
  have he {S : Finset V} {T : Finset E} (ht : T ⊆ g.edges S) (σ τ : V → Bool)
      (h : ∀ v ∈ S, σ v = τ v) : fkAligned g T σ ↔ fkAligned g T τ := by
    refine forall_congr' fun e => forall_congr' fun he => ?_
    rw [h _ (g.mem_edges.mp (ht he)).1, h _ (g.mem_edges.mp (ht he)).2]
  have hF (σ τ : V → Bool) (h : ∀ v ∈ R, σ v = τ v) : F σ = F τ := by
    have hi : colors A η σ ↔ colors A η τ :=
      forall_congr' fun v => forall_congr' fun hv => by rw [h v (ha hv)]
    by_cases hh : fkAligned g B τ ∧ colors A η τ <;> simp only [F, he hb σ τ h, hi, hh, ↓reduceIte]
  have hH (σ τ : V → Bool) (h : ∀ v ∈ U, σ v = τ v) : H σ = H τ := by
    simp only [H, he hc σ τ h]
  have hprod := Graph.spinAvg_mul_of_disjoint hd hF hH
  refine Eq.trans ?_ hprod
  refine congrArg Graph.spinAvg (funext fun σ => ?_)
  have hu : fkAligned g (B ∪ C) σ ↔ fkAligned g B σ ∧ fkAligned g C σ := by
    unfold fkAligned
    exact Finset.forall_mem_union
  by_cases h₁ : fkAligned g B σ <;> by_cases h₂ : fkAligned g C σ <;>
    by_cases h₃ : colors A η σ <;> simp [F, H, hu, h₁, h₂, h₃]

theorem colorMass_split {R U A : Finset V} (hd : Disjoint R U) (ha : A ⊆ R)
    {B C : Finset E} (hb : B ⊆ g.edges R) (hc : C ⊆ g.edges U) (η : V → Bool) :
    fkWiredMass (doubled g) (R ∪ U) (colors A η) (B ∪ C) =
      Real.exp (-2 * ∑ v ∈ U, exitStrength g R v) *
        (fkWiredMass (doubled g) R (colors A η) B * fkMass (doubled g) U C) := by
  unfold fkWiredMass fkMass
  rw [fkBond_split g hd hb hc, aligned_split (doubled g) hd ha hb hc]
  unfold spinFraction
  ring

end UniqueCFT.Erasure

end
