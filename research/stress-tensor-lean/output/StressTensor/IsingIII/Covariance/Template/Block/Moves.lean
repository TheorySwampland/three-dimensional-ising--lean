module

public import StressTensor.IsingIII.Covariance.Template.Block.Basic
public import StressTensor.IsingIII.Fluctuation.Locality

/-! A common finite set of possible changes for every block center. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Block

open QFTModel.Ising3D

variable {R : ℕ} {p q : Site} {S U : Finset Site}

/-- Each move specifies offsets, independently of the chosen center. -/
abbrev Move (R : ℕ) := ↥(box R).powerset

def moveAt (p : Site) (k : Move R) : Finset Site := k.val.image (· + p)

theorem moveAt_inside (p : Site) (k : Move R) : inside R p (moveAt p k) := by
  intro x hx i
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have h := Finset.mem_powerset.mp k.property hy
  rw [Pi.add_apply, add_sub_cancel_right]
  exact abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp h i))

theorem inside.sub_box (h : inside R p S) {x : Site} (hx : x ∈ S) : x - p ∈ box R :=
  Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (abs_le.mp (h x hx i))

theorem inside.exists_move (h : inside R p S) : ∃ k : Move R, moveAt p k = S := by
  have hs : S.image (· - p) ⊆ box R := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact h.sub_box hx
  refine ⟨⟨S.image (· - p), Finset.mem_powerset.mpr hs⟩, ?_⟩
  simp [moveAt, Finset.image_image, Function.comp_def]

theorem inside.card_le (h : inside R p S) : S.card ≤ (box R).card := by
  apply Finset.card_le_card_of_injOn (fun x => x - p)
  · exact fun _ hx => h.sub_box hx
  · exact fun _ _ _ _ he => sub_left_inj.mp he

theorem apart.sites (hpq : apart R p q) (hs : inside R p S) (hu : inside R q U)
    {x y : Site} (hx : x ∈ S) (hy : y ∈ U) : Fluctuation.apart x y := by
  obtain ⟨i, hi⟩ := hpq
  refine ⟨i, ?_⟩
  have hl := abs_le.mp (hs x hx i)
  have hr := abs_le.mp (hu y hy i)
  rw [lt_abs] at hi ⊢
  omega

end StressTensor.IsingIII.Covariance.Template.Block
end
