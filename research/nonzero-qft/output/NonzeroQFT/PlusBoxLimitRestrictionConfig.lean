module

public import NonzeroQFT.TorusBoundaryComparisonData

/-! Decomposition of plus-boundary configurations on nested boxes. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Cubic boxes are nested in the radius. -/
theorem box_subset_of_radius_le {r R : ℕ} (h : r ≤ R) : box r ⊆ box R := by
  intro x hx
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  have hcast : (r : ℤ) ≤ (R : ℤ) := by exact_mod_cast h
  exact fun i => ⟨(neg_le_neg hcast).trans (hx i).1, (hx i).2.trans hcast⟩

/-- Spin configurations on the sites of the outer box beyond the inner box. -/
abbrev BoxAnnulusConfig (r R : ℕ) := {x : ↥(box R) // x.val ∉ box r} → Bool

/-- Split a configuration on the outer box into its annulus and inner configurations. -/
def boxAnnulusEquiv {r R : ℕ} (h : r ≤ R) :
    BoxConfig R ≃ BoxAnnulusConfig r R × BoxConfig r where
  toFun τ := (fun x => τ x.val, fun x => τ ⟨x.val, box_subset_of_radius_le h x.property⟩)
  invFun p x := if hx : x.val ∈ box r then p.2 ⟨x.val, hx⟩ else p.1 ⟨x, hx⟩
  left_inv τ := by
    funext x
    change (if hx : x.val ∈ box r then τ ⟨x.val, box_subset_of_radius_le h hx⟩ else τ x) = τ x
    split <;> rfl
  right_inv p := by
    apply Prod.ext <;> funext x
    · change (if hx : x.val.val ∈ box r then p.2 ⟨x.val.val, hx⟩ else p.1 ⟨x.val, hx⟩) = p.1 x
      rw [dite_eq_right x.property]
    · change (if hx : x.val ∈ box r then p.2 ⟨x.val, hx⟩
          else p.1 ⟨⟨x.val, box_subset_of_radius_le h x.property⟩, hx⟩) = p.2 x
      rw [dite_eq_left x.property]

/-- Read the annulus spins, filling other sites with the plus value. -/
def boxAnnulusSpin (r R : ℕ) (b : BoxAnnulusConfig r R) (x : Site) : ℝ :=
  if hR : x ∈ box R then
    if hr : x ∈ box r then 1 else if b ⟨⟨x, hR⟩, hr⟩ then 1 else -1
  else 1

theorem abs_boxAnnulusSpin_le_one {r R : ℕ} (b : BoxAnnulusConfig r R) (x : Site) :
    |boxAnnulusSpin r R b x| ≤ 1 := by
  unfold boxAnnulusSpin
  split
  · split
    · simp
    · split <;> simp
  · simp

theorem localSpin_boxAnnulusEquiv_symm_of_mem {r R : ℕ} (h : r ≤ R)
    (b : BoxAnnulusConfig r R) (σ : BoxConfig r) {x : Site} (hx : x ∈ box r) :
    localSpin .plus ((boxAnnulusEquiv h).symm (b, σ)) x = localSpin .plus σ x := by
  simp [localSpin, boxAnnulusEquiv, box_subset_of_radius_le h hx, hx]

theorem localSpin_boxAnnulusEquiv_symm_of_notMem {r R : ℕ} (h : r ≤ R)
    (b : BoxAnnulusConfig r R) (σ : BoxConfig r) {x : Site} (hx : x ∉ box r) :
    localSpin .plus ((boxAnnulusEquiv h).symm (b, σ)) x = boxAnnulusSpin r R b x := by
  by_cases hR : x ∈ box R <;> simp [localSpin, boxAnnulusEquiv, boxAnnulusSpin, hR, hx]

/-- The plus spin read from a reassembled configuration uses the annulus as exterior data. -/
theorem localSpin_boxAnnulusEquiv_symm_eq_boxExteriorSpin {r R : ℕ} (h : r ≤ R)
    (b : BoxAnnulusConfig r R) (σ : BoxConfig r) (x : Site) :
    localSpin .plus ((boxAnnulusEquiv h).symm (b, σ)) x =
      boxExteriorSpin r (boxAnnulusSpin r R b) σ x := by
  by_cases hx : x ∈ box r
  · rw [localSpin_boxAnnulusEquiv_symm_of_mem h b σ hx]
    simp [localSpin, boxExteriorSpin, hx]
  · rw [localSpin_boxAnnulusEquiv_symm_of_notMem h b σ hx, boxExteriorSpin_of_notMem hx]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
