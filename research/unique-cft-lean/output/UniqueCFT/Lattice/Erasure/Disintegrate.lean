module

public import UniqueCFT.Lattice.Erasure.Window
public import UniqueCFT.Lattice.Erasure.Force

/-!
# The sum over protected records

Group each agreement domain first by its exposed vertices R, then by
the original disagreement sites in the remaining graph. The horizontal
couplings are unchanged. The vertical coupling at each remaining site
is the sum of the absolute field and the couplings lost to R.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
open UniqueCFT.Mixing UniqueCFT.Mirror

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
private theorem nested_powerset (D : Finset V) (F : Finset V → Finset V → ℝ) :
    (∑ S ∈ D.powerset, ∑ R ∈ S.powerset, F S R) =
      ∑ R ∈ D.powerset, ∑ T ∈ (D \ R).powerset, F (D \ T) R := by
  have he (S : Finset V) (hs : S ∈ D.powerset) :
      D.powerset.filter (· ⊆ S) = S.powerset := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun h => ⟨h.trans (Finset.mem_powerset.mp hs), h⟩⟩
  calc
    _ = ∑ S ∈ D.powerset, ∑ R ∈ D.powerset, if R ⊆ S then F S R else 0 := by
      refine Finset.sum_congr rfl fun S hs => ?_
      rw [← Finset.sum_filter, he S hs]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun R hr => ?_
      have hr' := Finset.mem_powerset.mp hr
      rw [← Finset.sum_filter]
      have hrev (S : Finset V) (hs : S ⊆ D) : D \ (D \ S) = S := by
        ext v
        simp only [Finset.mem_sdiff]
        exact ⟨fun ⟨h, hn⟩ => Classical.byContradiction fun t => hn ⟨h,t⟩,
          fun t => ⟨hs t, fun h => h.2 t⟩⟩
      refine Finset.sum_nbij' (fun S => D \ S) (fun T => D \ T) ?_ ?_ ?_ ?_ ?_
      · intro S hs
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.Subset.refl D)
          (Finset.mem_filter.mp hs).2)
      · intro T ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
        exact fun v hv => Finset.mem_sdiff.mpr ⟨hr' hv, fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp ht h)).2 hv⟩
      · exact fun S hs => hrev S (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)
      · exact fun T ht => hrev T ((Finset.mem_powerset.mp ht).trans Finset.sdiff_subset)
      · intro S hs
        rw [hrev S (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)]

variable (g : Graph V E) (h : V → ℝ) (x : V) (A K : Finset V)

/-- Coefficient of a record, independent of the terminal and receiver. -/
def recordWeight (R : Finset V) : ℝ :=
  if Disjoint R K then penalty |h| R * recordMass g A (preferred h) R R else 0

theorem recordWeight_nonneg (R : Finset V) : 0 ≤ recordWeight g h A K R := by
  unfold recordWeight
  split
  · exact mul_nonneg (penalty_pos _ _).le (recordMass_nonneg _ _ _ _ _)
  · exact le_rfl

private theorem record_term (J : Finset V) {R T : Finset V} (ht : T ⊆ Finset.univ \ R) :
    armTilt g h x J (Finset.univ \ T) * (doubled g).Z (Finset.univ \ (Finset.univ \ T)) 0 *
      (recordMass g A (preferred h) (Finset.univ \ T) R *
        (if Disjoint R K then 1 else 0)) =
    recordWeight g h A K R *
      (residual g (Finset.univ \ R) (|h| + exitStrength g R) T *
        (if x ∈ T then fkConnection (doubled g) T {x} J else 0)) := by
  let U := (Finset.univ \ R) \ T
  have he : Finset.univ \ T = R ∪ U := by
    ext v
    have hn : v ∈ T → v ∉ R := fun hv => (Finset.mem_sdiff.mp (ht hv)).2
    simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  have hd : Disjoint R U :=
    Finset.disjoint_sdiff.mono_right Finset.sdiff_subset
  have hc : Finset.univ \ (Finset.univ \ T) = T := by ext; simp
  have hu : recordMass g A (preferred h) (Finset.univ \ T) R =
      recordMass g A (preferred h) R R * (penalty (exitStrength g R) U * (doubled g).Z U 0) := by
    rw [he]
    exact recordMass_split _ _ _ hd
  have hw : penalty |h| (Finset.univ \ T) = penalty |h| R * penalty |h| U :=
    (congrArg _ he).trans (penalty_union _ hd)
  have hp : Real.exp (-2 * ∑ v ∈ U, (|h| + exitStrength g R) v) =
      penalty |h| U * penalty (exitStrength g R) U := penalty_add _ _ _
  unfold armTilt residual
  rw [hc, hu, hw, hp]
  by_cases hk : Disjoint R K <;> by_cases hx : x ∈ T <;>
    simp [recordWeight, hk, hx, U]
  ring

/-- No regular conditional probabilities are used. Impossible records
have weight zero and can be included in the same finite sum. -/
theorem protectedHit_eq (J : Finset V) :
    protectedHit g h x J A K =
      ∑ R ∈ Finset.univ.powerset, recordWeight g h A K R *
        residualSum g (Finset.univ \ R) (|h| + exitStrength g R) x J := by
  unfold protectedHit windowTest
  have he (S : Finset V) :
      colorTest (doubled g) A (preferred h) S
        (fun B => if Disjoint (g.reached B A) K then 1 else 0) =
      ∑ R ∈ S.powerset, recordMass g A (preferred h) S R * (if Disjoint R K then 1 else 0) :=
    colorTest_record g A (preferred h) S (fun R => if Disjoint R K then 1 else 0)
  simp only [he, residualSum, Finset.mul_sum]
  rw [nested_powerset]
  exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun T ht =>
    record_term g h x A K J (Finset.mem_powerset.mp ht)

end UniqueCFT.Erasure

end
