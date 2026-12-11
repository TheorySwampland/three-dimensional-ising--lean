module

public import NonGaussianQFT.Cutoff.Basic
public import NonGaussianQFT.Grid.Attach
public import NonGaussianQFT.Annulus.MovePin
import NonzeroQFT.ContactKernel

/-! Expected size of the selected layers. Before the threshold every pin
counts. From the threshold onward, a pin counts only on a deficient prefix.
The simultaneous estimate uses finitely many layer indices and patch sites. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Filter

/-- The enlarged patch is contained in the translated box of twice the radius. -/
theorem patch_card_le (a : Site) {s : ℕ} (hs : 0 < s) :
    ((patch a s).card : ℝ) ≤ 125 * (s : ℝ)^3 := by
  have hsub : box (s + s / 4) ⊆ box (2 * s) := by
    intro w hw
    exact mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp hw).trans (by omega))
  rw [patch, Grid.translate, Finset.card_map]
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
  have h := card_box_mul_le 2 s hs
  norm_num at h
  exact h

/-- Every site in the patch has enough height for the prefix tail estimate. -/
theorem patch_height {a w : Site} {s : ℕ} {i : Fin 3}
    (ha : 3 * (s : ℤ) ≤ 2 * a i) (hw : w ∈ patch a s) : (s : ℤ) ≤ 4 * w i := by
  have hd : w - a ∈ box (s + s / 4) := Grid.mem_translate.mp hw
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply] at hd
  have := (hd i).1
  omega

private theorem selected_card_eq_sum (ν : CriticalState) (d t N n : ℕ) (α : ℝ)
    (a : Site) (A : Finset Site) (j : ℕ) :
    ((selected ν d t N n α a A j).card : ℝ) =
      ∑ w ∈ patch a (rad d t N 0),
        if w ∈ A ∧ (j < n ∨ prefixScore ν d t N j w A < α * (j : ℝ)) then 1 else 0 := by
  have he : selected ν d t N n α a A j =
      (patch a (rad d t N 0)).filter fun w =>
        w ∈ A ∧ (j < n ∨ prefixScore ν d t N j w A < α * (j : ℝ)) := by
    ext w
    simp only [selected, Finset.mem_filter, Finset.mem_inter]
    tauto
  rw [he, Finset.sum_boole]

/-- The initial selected layers cost at most a constant times the
susceptibility. Later layers gain the exponential prefix tail factor. -/
theorem HasPrefixTail.exists_selected_card_le {ν : CriticalState} {d : ℕ} {α C ρ : ℝ}
    (h : HasPrefixTail ν d α C ρ) (hd : 2 ≤ d) (_hα : 0 < α) (hC : 0 < C) (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t N n : ℕ, 0 < t → n ≤ N →
      let s := rad d t N 0
      ∀ (i : Fin 3) (a : Site), 3 * (s : ℤ) ≤ 2 * a i →
      ∀ᶠ r in atTop, ∀ j : ℕ, j ≤ N →
        Grid.attached r i (fun A => ((selected ν d t N n α a A j).card : ℝ)) ≤
          K * boxSusceptibility ν s * (if j < n then 1 else ρ^j) := by
  obtain ⟨B, hB, hpin⟩ := exists_pin_le ν
  have hmax : 0 < max C B := hC.trans_le (le_max_left _ _)
  refine ⟨125 * max C B, by positivity, ?_⟩
  intro t N n ht _ s i a ha
  have hs : 0 < s := rad_pos (by omega) ht N 0
  have hs' : 0 < (s : ℝ) := by positivity
  have hχ := ν.boxSusceptibility_pos s
  have htail : ∀ᶠ r in atTop, ∀ j ∈ Finset.Iic N, ∀ w ∈ patch a s,
      Grid.attached r i (fun A =>
        if w ∈ A ∧ prefixScore ν d t N j w A < α * (j : ℝ) then 1 else 0) ≤
        C * (boxSusceptibility ν s / (s : ℝ)^3) * ρ^j := by
    refine (eventually_all_finset _).mpr fun j hj => (eventually_all_finset _).mpr fun w hw => ?_
    exact h t N j ht (Finset.mem_Iic.mp hj) i w (patch_height ha hw)
  filter_upwards [htail, eventually_subset_box (patch a s)] with r hr hbox
  intro j hj
  have hsite (w : Site) (hw : w ∈ patch a s) :
      Grid.attached r i (fun A =>
        if w ∈ A ∧ (j < n ∨ prefixScore ν d t N j w A < α * (j : ℝ)) then 1 else 0) ≤
        max C B * (boxSusceptibility ν s / (s : ℝ)^3) * (if j < n then 1 else ρ^j) := by
    by_cases hjn : j < n
    · have hw' := patch_height ha hw
      simp only [hjn, true_or, and_true, ite_true, mul_one]
      rw [Grid.attached_pin (hbox hw) (show 0 < w i by omega)]
      exact (Grid.G_le_spinCorrelation ν _ _ _).trans
        ((hpin s hs i w (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (by positivity)))
    · simp only [hjn, false_or, ite_false]
      exact (hr j (Finset.mem_Iic.mpr hj) w hw).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
  simp only [selected_card_eq_sum, Grid.attached_sum]
  refine (Finset.sum_le_card_nsmul _ _ _ hsite).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (patch_card_le a hs) ?_).trans_eq ?_
  · split <;> positivity
  · field_simp

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
