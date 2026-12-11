module

public import NonGaussianQFT.Current.PairingVisit

/-! The four-source switching identity in unnormalized current coordinates. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- In the four-source sector the component of the first label contains either
one or three other labels. Two prescribed partners therefore detect all three. -/
private theorem partner_count {n m : State E} {a b c d : V}
    (h : g.source n + g.source m = pair a b + pair c d) :
    (if b ∈ g.root a n m then (1 : ℝ) else 0) + (if c ∈ g.root a n m then 1 else 0) +
      (if d ∈ g.root a n m then 1 else 0) - 1 =
    2 * (if b ∈ g.root a n m then (if c ∈ g.root a n m then 1 else 0) else 0) := by
  let C := g.root a n m
  have hn : (∑ v ∈ C, g.source n v) = 0 :=
    g.sum_source_eq_zero fun _ he => g.cluster_closed a (Finset.mem_union_left _ he)
  have hm : (∑ v ∈ C, g.source m v) = 0 :=
    g.sum_source_eq_zero fun _ he => g.cluster_closed a (Finset.mem_union_right _ he)
  have hs : (∑ v ∈ C, (g.source n + g.source m) v) = 0 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, hn, hm, add_zero]
  rw [h] at hs
  have ha : a ∈ C := g.mem_cluster_self _ _
  simp only [pair, Pi.add_apply, Finset.sum_add_distrib, Current.vertex, Pi.single_apply,
    Finset.sum_ite_eq', ha, ite_true] at hs
  dsimp only [C] at hs
  by_cases hb : b ∈ g.root a n m <;> by_cases hc : c ∈ g.root a n m <;>
    by_cases hd : d ∈ g.root a n m <;>
    simp [hb, hc, hd, CharTwo.add_self_eq_zero] at hs <;> norm_num [hb, hc, hd]

/-- Every pairing counts a single partner event under the common four-source law. -/
private theorem pair_product (D : Finset V) (a b c d : V) :
    g.Z D (pair a b) * g.Z D (pair c d) =
    g.two D (pair a b + pair c d) 0 (fun n m => if b ∈ g.root a n m then 1 else 0) :=
  ((g.two_pair D a b (pair c d) (fun _ => 1)).trans (g.two_const_one D _ _)).symm

/-- In the same law, the joined mass counts simultaneous visits to both partners. -/
private theorem joinedMass_eq_sector (D : Finset V) (a b c d : V) :
    g.joinedMass D a b c d =
    g.two D (pair a b + pair c d) 0 (fun n m =>
      if b ∈ g.root a n m then (if c ∈ g.root a n m then 1 else 0) else 0) :=
  (g.two_pair D a b (pair c d) (fun U => if c ∈ g.cluster U a then 1 else 0)).symm

/-- The excess of the sum of the three pair products over the four-point term
is twice the mass of a connection between the two source pairs. This identity
also holds for repeated labels and when a source sector has zero mass. -/
theorem deficit_eq (D : Finset V) (a b c d : V) :
    g.deficit D a b c d = 2 * g.joinedMass D a b c d := by
  have hac : pair a c + pair b d = pair a b + pair c d := by unfold pair; ac_rfl
  have had : pair a d + pair b c = pair a b + pair c d := by unfold pair; ac_rfl
  rw [deficit, g.pair_product D a b c d, g.pair_product D a c b d, g.pair_product D a d b c,
    hac, had, ← g.two_const_one D (pair a b + pair c d) 0, g.joinedMass_eq_sector]
  unfold two
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  by_cases hn : g.source n = pair a b + pair c d
  · by_cases hm : g.source m = 0
    · have hs : g.source n + g.source m = pair a b + pair c d := by rw [hn, hm, add_zero]
      rw [← mul_add, ← mul_add, ← mul_sub, g.partner_count hs]
      ring
    · simp [mass, hm]
  · simp [mass, hn]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
