module

public import IsingI.WireBound.Influence
import IsingI.WireBound.Geometry
import IsingI.Harnack.Cut
import IsingI.Harnack.Separator
import IsingI.Barrier.Response

/-! The lattice sphere is still a separator after attaching the two
auxiliary vertices. Only ordinary lattice vertices lie on the sphere. -/

@[expose] public section
noncomputable section
namespace IsingI.WireBound

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS

private def inner (T : Finset Site) (o : Site) (s : ℕ) : Set (↥T ⊕ Bool) :=
  {x | Sum.elim (fun i : ↥T => latticeRadius (i.val - o) < s) (fun a => a = false) x}

private def layer (T : Finset Site) (o : Site) (s : ℕ) : Set (↥T ⊕ Bool) :=
  {x | Sum.elim (fun i : ↥T => latticeRadius (i.val - o) = s) (fun _ : Bool => False) x}

private theorem split_join {T : Finset Site} {o : Site} {s : ℕ}
    {h k : ↥T → ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hlic : ∀ i : ↥T, s < latticeRadius (i.val - o) → h i = 0)
    (hric : ∀ i : ↥T, latticeRadius (i.val - o) < s → k i = 0)
    (b : ↥T ⊕ Bool) (hb : b ∉ inner T o s) (hb' : b ∉ layer T o s)
    {q A B : ℝ} (hq : 0 < q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hl : ∀ i j : Site, latticeRadius (i - o) = s → latticeRadius (j - o) = s → q ≤ G T i j)
    (hu : ∀ i : ↥T, latticeRadius (i.val - o) = s →
      correlation (join (Harnack.coupling (graph T)) h k) 0 (.inr false) (.inl i) ≤ A)
    (hv : ∀ i : ↥T, latticeRadius (i.val - o) = s →
      correlation (join (Harnack.coupling (graph T)) h k) 0 b (.inl i) ≤ B) :
    q * correlation (join (Harnack.coupling (graph T)) h k) 0 (.inr false) b ≤ 2 * A * B := by
  have hresp : Harnack.Response (↥T ⊕ Bool) := fun hJ hu hv hs => Barrier.response hJ hu hv hs
  refine Harnack.split_bound hresp (join_nonneg (Harnack.coupling_nonneg (graph T)) hh hk)
    (F := layer T o s) (a := .inr false) (not_false) hb' ⟨inner T o s, rfl, hb, ?_⟩
    hq hA hB ?_ ?_ ?_
  · rintro (i | a) (j | b) hi hj hif hjf
    · exact Harnack.cut o s i j hi
        (lt_of_le_of_ne (not_lt.mp hj) (fun h => hjf h.symm))
    · cases b
      · exact (hj rfl).elim
      · exact ⟨hric i hi, rfl⟩
    · change a = false at hi
      subst a
      exact ⟨rfl, hlic j (lt_of_le_of_ne (not_lt.mp hj) (fun h => hjf h.symm))⟩
    · exact ⟨rfl, rfl⟩
  · rintro (i | a) hi (j | b) hj
    · have h := hl i.val j.val hi hj
      rw [← Harnack.grid_correlation T i j] at h
      exact h.trans (ordinary_le_join (Harnack.coupling_nonneg (graph T)) hh hk i j)
    · exact False.elim hj
    · exact False.elim hi
    · exact False.elim hi
  · rintro (i | a) hi
    · exact hu i hi
    · exact False.elim hi
  · rintro (i | a) hi
    · exact hv i hi
    · exact False.elim hi

private theorem off_field {T : Finset Site} {o : Site} {s r : ℕ} (hrs : r < s)
    (t : ℝ) (i : ↥T) (hi : s < latticeRadius (i.val - o)) : boxField t T o r i = 0 :=
  ite_eq_right (fun h => (hrs.trans hi).not_ge (mem_cube.mp h))

/-- The one-wire separator estimate, before absorption. -/
theorem single_step {t : ℝ} (ht : 0 ≤ t) (r : ℕ) : SingleStep (mag t) r := by
  intro T o s hrs _ y hy hys q A B hq hA hB hl hu hv
  rw [mag_of_mem t o r hy, ← one_left]
  refine split_join (boxField_nonneg ht T o r) le_rfl (off_field hrs t)
    (fun _ _ => rfl) (.inl ⟨y, hy⟩) (not_lt.mpr hys.le) (Ne.symm hys.ne)
    hq hA hB hl ?_ ?_
  · intro i hi
    rw [one_left]
    simpa only [mag_of_mem t o r i.property] using hu i.val hi
  · intro i hi
    refine (one_upper (Harnack.coupling_nonneg (graph T)) _ ⟨y, hy⟩ i).trans ?_
    rw [Harnack.grid_correlation]
    simpa only [mag_of_mem t o r hy, mag_of_mem t o r i.property] using hv i.val hi

/-- The signs of the two wired boxes remain distinct. The shell lies
strictly between them, even in the presence of both families of new edges. -/
theorem double_step {t : ℝ} (ht : 0 ≤ t) (r : ℕ) : DoubleStep (mag t) (wire t) r := by
  intro T o p s hrs _ _ hfar q A B hq hA hB hl hu hv
  have h₁ := boxField_nonneg ht T o r
  have h₂ := boxField_nonneg ht T p r
  have hright (i : ↥T) (hi : latticeRadius (i.val - o) < s) : boxField t T p r i = 0 := by
    apply ite_eq_right
    intro h
    have hd := radius_triangle p i.val o
    rw [radius_symm p i.val] at hd
    have := mem_cube.mp h
    omega
  rw [wire_eq]
  refine split_join h₁ h₂ (off_field hrs t) hright (.inr true) (by decide : true ≠ false)
    not_false hq hA hB hl ?_ ?_
  · intro i hi
    refine (two_upper (Harnack.coupling_nonneg (graph T)) h₁ h₂ i).1.trans ?_
    simpa only [mag_of_mem t o r i.property, mag_of_mem t p r i.property, wire_eq] using hu i.val hi
  · intro i hi
    refine (two_upper (Harnack.coupling_nonneg (graph T)) h₁ h₂ i).2.trans ?_
    simpa only [mag_of_mem t o r i.property, mag_of_mem t p r i.property, wire_eq] using hv i.val hi

end IsingI.WireBound
end
