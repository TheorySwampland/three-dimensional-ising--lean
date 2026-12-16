module

public import UniqueCFT.Lattice.Erasure.PinnedPartition

/-!
# Fixed signed colors compared with a single wired boundary

If a set of open edges allows the prescribed boundary colors, translation
by one admissible coloring matches the set of allowable assignments with
the homogeneous boundary condition. The same translation works after
deleting any subset of the open edges. Incompatible configurations have
zero mass, so both comparisons below hold without any sign restriction.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
open UniqueCFT.Mixing

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (A : Finset V) (η : V → Bool)

omit [Fintype E] [DecidableEq E] in
private theorem same_color_fraction {B : Finset E} {δ : V → Bool}
    (ha : fkAligned g B δ) (hc : colors A η δ) :
    spinFraction (fun σ => fkAligned g B σ ∧ colors A η σ) =
      spinFraction (fun σ => fkAligned g B σ ∧ colors A (fun _ => true) σ) := by
  let τ (v : V) := !δ v
  have ht : fkAligned g B τ := fun e he => congrArg (!·) (ha e he)
  unfold spinFraction Graph.spinAvg
  congr 1
  refine Fintype.sum_equiv (spinShift τ) _ _ fun σ => ?_
  have hh : fkAligned g B (spinShift τ σ) ↔ fkAligned g B σ := by
    change fkAligned g B (spinXor τ σ) ↔ _
    constructor
    · intro h
      simpa only [spinXor_self_left] using fkAligned_xorClosed g B τ _ ht h
    · exact fkAligned_xorClosed g B τ σ ht
  have hs : colors A (fun _ => true) (spinShift τ σ) ↔ colors A η σ := by
    refine forall_congr' fun v => forall_congr' fun hv => ?_
    change ((!δ v) ^^ σ v) = true ↔ σ v = η v
    rw [hc v hv]
    cases η v <;> cases σ v <;> decide
  by_cases h : fkAligned g B σ ∧ colors A η σ <;> simp [hh, hs, h]

omit [Fintype E] [DecidableEq E] in
private theorem oriented_fraction (B : Finset E) :
    spinFraction (fun σ => fkAligned g B σ ∧ fkWired A ∅ σ) =
      orientations A * spinFraction (fun σ => fkAligned g B σ ∧ colors A (fun _ => true) σ) := by
  have ha (σ : V → Bool) : fkAligned g B (fun v => !σ v) ↔ fkAligned g B σ := by
    simp [fkAligned]
  have he (P : (V → Bool) → Prop) :
      spinFraction (fun σ => fkAligned g B σ ∧ P σ) =
        Graph.spinAvg (fun σ => if P σ then (if fkAligned g B σ then 1 else 0) else 0) := by
    refine congrArg Graph.spinAvg (funext fun σ => ?_)
    by_cases h : P σ <;> simp [h]
  rw [he, he]
  exact spinAvg_wire A (fun σ => if fkAligned g B σ then (1 : ℝ) else 0)
    (fun σ => by simp only [ha])

private theorem mass_oriented (D : Finset V) {B : Finset E} {δ : V → Bool}
    (ha : fkAligned g B δ) (hc : colors A η δ) :
    orientations A * fkWiredMass g D (colors A η) B =
      fkWiredMass g D (fkWired A ∅) B := by
  unfold fkWiredMass
  rw [same_color_fraction g A η ha hc, oriented_fraction, mul_left_comm]

/-- The fixed-color mass obeys the lower side of the lattice inequality
against the wired law, even when the signed colors occur on the larger
of two domains. -/
theorem color_mass_lattice {D D' : Finset V} (hD : D ⊆ D') {B C : Finset E}
    (hb : B ⊆ g.edges D) :
    fkWiredMass g D (fkWired A ∅) B * fkWiredMass g D' (colors A η) C ≤
      fkWiredMass g D (colors A η) (B ∩ C) * fkWiredMass g D' (fkWired A ∅) (B ∪ C) := by
  by_cases h : ∃ δ, fkAligned g C δ ∧ colors A η δ
  · obtain ⟨δ, ha, hc⟩ := h
    have ha' : fkAligned g (B ∩ C) δ := fun e he => ha e (Finset.mem_inter.mp he).2
    apply le_of_mul_le_mul_left _ (orientations_pos A)
    rw [mul_left_comm (orientations A), mass_oriented g A η D' ha hc,
      ← mul_assoc (orientations A), mass_oriented g A η D ha' hc]
    exact fkWiredMass_lattice g hD (fkWired_xorClosed _ _) (fkWired_xorClosed _ _)
      (fun _ => id) hb C
  · have hc : fkWiredMass g D' (colors A η) C = 0 := by
      have h' (δ : V → Bool) : ¬ (fkAligned g C δ ∧ colors A η δ) := fun hh => h ⟨δ, hh⟩
      simp [fkWiredMass, spinFraction, Graph.spinAvg, h']
    rw [hc, mul_zero]
    exact mul_nonneg (fkWiredMass_nonneg _ _ _ _) (fkWiredMass_nonneg _ _ _ _)

/-- Field-induced boundary incompatibility becomes more costly on a
larger domain, relative to the all-aligned reference distribution. -/
theorem color_ratio_antitone :
    Antitone (fun S => fkWiredZ g S (colors A η) / fkWiredZ g S (fkWired A ∅)) := by
  intro D D' hD
  apply (div_le_div_iff₀ (fkWiredZ_pos g D' (fkWired_nonempty A ∅))
    (fkWiredZ_pos g D (fkWired_nonempty A ∅))).mpr
  rw [mul_comm, ← fkWiredMass_sum, ← fkWiredMass_sum, ← fkWiredMass_sum, ← fkWiredMass_sum]
  exact four_functions_powerset (g.edges_mono hD) _ _ _ _
    (fkWiredMass_nonneg _ _ _) (fkWiredMass_nonneg _ _ _)
    (fkWiredMass_nonneg _ _ _) (fkWiredMass_nonneg _ _ _)
    (fun _ hb _ _ => color_mass_lattice g A η hD hb)

/-- Signed colors can only decrease the probability of an increasing
bond test relative to the homogeneous wiring on the same domain. -/
theorem color_test_le (D : Finset V) {F : Finset E → ℝ} (hn : 0 ≤ F) (hm : Monotone F) :
    fkWiredExpectation g D (colors A η) F ≤ fkWiredExpectation g D (fkWired A ∅) F := by
  have hz := fkWiredZ_pos g D (P := colors A η) ⟨η, fun _ _ => rfl⟩
  apply (div_le_div_iff₀ hz (fkWiredZ_pos g D (fkWired_nonempty A ∅))).mpr
  rw [← fkWiredMass_sum, ← fkWiredMass_sum, mul_comm _ (∑ B ∈ (g.edges D).powerset,
    fkWiredMass g D (colors A η) B)]
  refine holley_powerset (Finset.Subset.refl _) (fkWiredMass_nonneg g D (colors A η))
    (fkWiredMass_nonneg g D (fkWired A ∅)) ?_ hn hm
  intro B _ C hc
  rw [mul_comm, Finset.inter_comm, Finset.union_comm]
  exact color_mass_lattice g A η (Finset.Subset.refl _) hc

end UniqueCFT.Erasure

end
