module

public import StressTensor.IsingIII.Score.Sparse.Group

/-! Each group uses all six signed axial directions at a consecutive
block of radii divisible by four. This leaves room for the whole one-site
neighborhood of every selected spin. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open QFTModel.Ising3D
open StressTensor.IsingIII.Fluctuation

/-- The two signs of the `i`-th radius of group `j`. -/
def axisOffset {k : ℕ} (j : ℕ) (b : Bool) (i : Fin k) : ℤ :=
  if b then -4 * ((↑(j * k) : ℤ) + i.val + 1) else 4 * ((↑(j * k) : ℤ) + i.val + 1)

/-- A complete block of signed axial orbits around the anchor. -/
def groupSites (k j : ℕ) (p : Site) : Finset Site :=
  Finset.univ.image fun t : Fin 3 × Bool × Fin k =>
    p + Pi.single t.1 (axisOffset j t.2.1 t.2.2)

variable {k j l n : ℕ} {p x y : Site}

theorem mem_groupSites :
    x ∈ groupSites k j p ↔ ∃ (d : Fin 3) (b : Bool) (i : Fin k),
      x = p + Pi.single d (axisOffset j b i) := by
  constructor
  · intro h
    obtain ⟨⟨d, b, i⟩, _, he⟩ := Finset.mem_image.mp h
    exact ⟨d, b, i, he.symm⟩
  · rintro ⟨d, b, i, rfl⟩
    exact Finset.mem_image.mpr ⟨(d, b, i), Finset.mem_univ _, rfl⟩

private theorem in_block (hj : j < n) (i : Fin k) : j * k + i.val < k * n := by
  have h := Nat.mul_le_mul_right k (show j.succ ≤ n from hj)
  rw [Nat.succ_mul, Nat.mul_comm n k] at h
  omega

private theorem indices {i u : Fin k} (h : j * k + i.val = l * k + u.val) :
    j = l ∧ i = u := by
  have hj : j = l := by
    rcases lt_trichotomy j l with h₁ | h₁ | h₁
    · have hh := in_block h₁ i
      rw [Nat.mul_comm k l] at hh
      omega
    · exact h₁
    · have hh := in_block h₁ u
      rw [Nat.mul_comm k j] at hh
      omega
  subst l
  exact ⟨rfl, Fin.ext (Nat.add_left_cancel h)⟩

/-- Two points within two coordinate steps must have identical labels. -/
private theorem same_label {d e : Fin 3} {b c : Bool} {i u : Fin k}
    (h : ∀ a, |(p + Pi.single d (axisOffset j b i) : Site) a -
      (p + Pi.single e (axisOffset l c u) : Site) a| ≤ 2) :
    j = l ∧ d = e ∧ b = c ∧ i = u := by
  have hh := abs_le.mp (h d)
  simp only [Pi.add_apply, add_sub_add_left_eq_sub, Pi.single_eq_same] at hh
  have hde : d = e := by
    by_contra hde
    simp only [Pi.single_apply, hde, ite_false, sub_zero, axisOffset] at hh
    split at hh <;> omega
  subst e
  rw [Pi.single_eq_same] at hh
  have he : j * k + i.val = l * k + u.val := by
    unfold axisOffset at hh
    split_ifs at hh <;> omega
  obtain ⟨rfl, rfl⟩ := indices he
  refine ⟨rfl, rfl, ?_, rfl⟩
  cases b <;> cases c <;> simp [axisOffset] at hh ⊢ <;> omega

theorem groupSites_card (k j : ℕ) (p : Site) : (groupSites k j p).card = 6 * k := by
  unfold groupSites
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]
  · ring
  rintro ⟨d, b, i⟩ ⟨e, c, u⟩ h
  change p + Pi.single d (axisOffset j b i) = p + Pi.single e (axisOffset j c u) at h
  have hh (a : Fin 3) := congrFun h a
  have hclose (a : Fin 3) : |(p + Pi.single d (axisOffset j b i) : Site) a -
      (p + Pi.single e (axisOffset j c u) : Site) a| ≤ 2 := by rw [hh]; simp
  obtain ⟨_, rfl, rfl, rfl⟩ := same_label hclose
  rfl

theorem groupSites_spaced (hx : x ∈ groupSites k j p) (hy : y ∈ groupSites k l p)
    (h : j ≠ l ∨ x ≠ y) : spaced x y := by
  obtain ⟨d, b, i, rfl⟩ := mem_groupSites.mp hx
  obtain ⟨e, c, u, rfl⟩ := mem_groupSites.mp hy
  unfold spaced
  by_contra! hn
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_label hn
  exact h.elim (· rfl) (· rfl)

theorem groupSites_far (hx : x ∈ groupSites k j p) : ¬close p x := by
  obtain ⟨d, b, i, rfl⟩ := mem_groupSites.mp hx
  intro h
  have hh := abs_le.mp (h d)
  simp only [Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left, axisOffset] at hh
  split at hh <;> omega

theorem groupSites_box (hj : j < n) (hx : x ∈ groupSites k j p) (hxy : close x y) :
    y - p ∈ box (4 * (k * n + 1)) := by
  obtain ⟨d, b, i, rfl⟩ := mem_groupSites.mp hx
  have hi := in_block hj i
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply]
  intro a
  have hh := abs_le.mp (hxy a)
  simp only [Pi.add_apply, Pi.single_apply, axisOffset] at hh
  split_ifs at hh <;> omega

/-- The same sequence of groups works for every finite truncation. -/
theorem groupSites_layout (k : ℕ) (p : Site) :
    Layout k p (fun j => groupSites k j p) where
  card j := groupSites_card k j p
  separate _ _ _ hx _ hy h := groupSites_spaced hx hy h
  away _ _ hx := groupSites_far hx
  bound _ _ hj _ hx _ hxy := groupSites_box hj hx hxy

end StressTensor.IsingIII.Score.Sparse
end
