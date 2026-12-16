module

public import UniqueCFT.Lattice.Erasure.Sign
public import UniqueCFT.Lattice.Mixing.Force

/-!
# A wired agreement sector and its connection to a buffer

The reference law puts A in the first sector with one common spin.
Within this law, imposing the same conditions on another set K increases
the probability of a connection between A and K.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
open UniqueCFT.Mixing

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (A K : Finset V)

/-- A test of the real edges, without any extra wiring edges. -/
def joins (B : Finset E) : ℝ := if fkConnects g A K B then 1 else 0

omit [Fintype V] [DecidableEq E] in
theorem joins_nonneg : 0 ≤ joins g A K := by
  intro B
  change 0 ≤ if fkConnects g A K B then (1 : ℝ) else 0
  split <;> norm_num

omit [Fintype V] [DecidableEq E] in
theorem joins_mono : Monotone (joins g A K) := by
  intro B C h
  by_cases hb : fkConnects g A K B
  · simp [joins, hb, fkConnects_mono g A K h hb]
  · exact (ite_eq_right hb).trans_le (joins_nonneg g A K C)

theorem expectation_nonneg (S : Finset V) {P : (V → Bool) → Prop} (hp : ∃ σ, P σ)
    {F : Finset E → ℝ} (hf : 0 ≤ F) : 0 ≤ fkWiredExpectation g S P F :=
  div_nonneg (Finset.sum_nonneg fun B _ => mul_nonneg (fkWiredMass_nonneg _ _ _ _) (hf B))
    (fkWiredZ_pos _ _ hp).le

/-- Probability of a connection to K, when only A is wired. -/
def referenceCross (S : Finset V) : ℝ :=
  fkWiredExpectation g S (fkWired A ∅) (joins g A K)

theorem referenceCross_nonneg : 0 ≤ referenceCross g A K :=
  fun S => expectation_nonneg g S (fkWired_nonempty A ∅) (joins_nonneg g A K)

theorem referenceCross_mono : Monotone (referenceCross g A K) :=
  fun _ _ h => fkWiredExpectation_mono g h (fkWired_xorClosed A ∅)
    (fkWired_xorClosed A ∅) (fun _ => id) (fkWired_nonempty A ∅)
    (joins_nonneg g A K) (joins_mono g A K)

omit [Fintype V] [DecidableEq V] in
private theorem wire_left (σ : V → Bool) (h : fkWired A K σ) : fkWired A ∅ σ :=
  ⟨h.1, by simp⟩

theorem referenceCross_le (S : Finset V) :
    referenceCross g A K S ≤ fkWiredConnection g S A K := by
  have h := fkWiredExpectation_mono g (Finset.Subset.refl S) (fkWired_xorClosed A ∅)
    (fkWired_xorClosed A K) (wire_left A K) (fkWired_nonempty A K)
    (joins_nonneg g A K) (joins_mono g A K)
  simpa only [referenceCross, fkWiredExpectation, fkWiredConnection, joins, mul_ite,
    mul_zero, mul_one] using h

/-- A stronger homogeneous condition becomes more likely on enlarging
the domain, even after imposing a weaker condition. -/
theorem stronger_ratio_mono {P Q : (V → Bool) → Prop}
    (hp : XorClosed P) (hq : XorClosed Q) (hqp : ∀ σ, Q σ → P σ) (hex : ∃ σ, P σ) :
    Monotone (fun S => fkWiredZ g S Q / fkWiredZ g S P) := by
  intro S T h
  apply (div_le_div_iff₀ (fkWiredZ_pos g S hex) (fkWiredZ_pos g T hex)).mpr
  rw [mul_comm _ (fkWiredZ g S P)]
  simp only [← fkWiredMass_sum]
  refine four_functions_powerset (g.edges_mono h) _ _ _ _
    (fkWiredMass_nonneg _ _ _) (fkWiredMass_nonneg _ _ _)
    (fkWiredMass_nonneg _ _ _) (fkWiredMass_nonneg _ _ _) ?_
  intro B hb C _
  exact fkWiredMass_four g h hq hp (fun σ τ hs ht => hp σ τ (hqp σ hs) ht)
    (fun _ hs _ => hs) hb C

/-- Additional tilt from forcing the second set into the same sector
and wiring that set separately. -/
def secondTilt (S : Finset V) : ℝ :=
  if A ∪ K ⊆ S then fkWiredZ g S (fkWired A K) / fkWiredZ g S (fkWired A ∅) else 0

omit [DecidableEq E] in
theorem secondTilt_nonneg : 0 ≤ secondTilt g A K := by
  intro S
  change 0 ≤ secondTilt g A K S
  unfold secondTilt
  split
  · exact div_nonneg (fkWiredZ_pos _ _ (fkWired_nonempty _ _)).le
      (fkWiredZ_pos _ _ (fkWired_nonempty _ _)).le
  · exact le_rfl

theorem secondTilt_mono : Monotone (secondTilt g A K) := by
  intro S T h
  by_cases hs : A ∪ K ⊆ S
  · rw [secondTilt, secondTilt, ite_eq_left hs, ite_eq_left (hs.trans h)]
    exact stronger_ratio_mono g (fkWired_xorClosed A ∅) (fkWired_xorClosed A K)
      (wire_left A K) (fkWired_nonempty A ∅) h
  · rw [secondTilt, ite_eq_right hs]
    exact secondTilt_nonneg g A K T

/-- First-sector weights under the all-aligned boundary condition. -/
def reference (D S : Finset V) : ℝ :=
  if A ⊆ S then fkWiredZ g S (fkWired A ∅) * g.Z (D \ S) 0 else 0

theorem reference_nonneg (D : Finset V) : 0 ≤ reference g A D := by
  intro S
  change 0 ≤ reference g A D S
  unfold reference
  split
  · exact mul_nonneg (fkWiredZ_pos _ _ (fkWired_nonempty _ _)).le (g.Z_pos _).le
  · exact le_rfl

theorem reference_pos {D : Finset V} (h : A ⊆ D) :
    0 < ∑ S ∈ D.powerset, reference g A D S := by
  refine Finset.sum_pos' (fun S _ => reference_nonneg g A D S)
    ⟨D, Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩
  rw [reference, ite_eq_left h]
  exact mul_pos (fkWiredZ_pos _ _ (fkWired_nonempty _ _)) (g.Z_pos _)

theorem reference_lattice (D S T : Finset V) :
    reference g A D S * reference g A D T ≤
      reference g A D (S ∩ T) * reference g A D (S ∪ T) := by
  have hn := mul_nonneg (reference_nonneg g A D (S ∩ T)) (reference_nonneg g A D (S ∪ T))
  by_cases ha : A ⊆ S
  · by_cases hb : A ⊆ T
    · have hi : A ⊆ S ∩ T := Finset.subset_inter ha hb
      have hu : A ⊆ S ∪ T := ha.trans Finset.subset_union_left
      simp only [reference, ha, hb, hi, hu, ↓reduceIte]
      rw [mul_mul_mul_comm, mul_mul_mul_comm _ (g.Z (D \ (S ∩ T)) 0)]
      have h := g.Z_logSupermodular (D \ S) (D \ T)
      rw [← Finset.sdiff_union_distrib,
        show D \ S ∪ D \ T = D \ (S ∩ T) by ext; simp; tauto, mul_comm (g.Z (D \ (S ∪ T)) 0)] at h
      exact mul_le_mul (wired_partition_lattice g A S T) h
        (mul_nonneg (g.Z_pos _).le (g.Z_pos _).le)
        (mul_nonneg (fkWiredZ_pos _ _ (fkWired_nonempty _ _)).le
          (fkWiredZ_pos _ _ (fkWired_nonempty _ _)).le)
    · rw [show reference g A D T = 0 from ite_eq_right hb, mul_zero]
      exact hn
  · rw [show reference g A D S = 0 from ite_eq_right ha, zero_mul]
    exact hn

theorem reference_tilt (D S : Finset V) :
    reference g A D S * secondTilt g A K S = forcedWeight g g D ∅ ∅ A K S := by
  by_cases hu : A ∪ K ⊆ S
  · have ha := (Finset.union_subset_iff.mp hu).1
    simp only [reference, secondTilt, forcedWeight, Finset.union_empty, hu, ha, ↓reduceIte]
    rw [mul_right_comm, mul_div_cancel₀ _ (fkWiredZ_pos _ _ (fkWired_nonempty _ _)).ne']
  · simp [secondTilt, forcedWeight, hu]

end UniqueCFT.Erasure

end
