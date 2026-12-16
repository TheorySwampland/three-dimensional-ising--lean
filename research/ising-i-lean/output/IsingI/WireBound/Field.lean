module

public import IsingI.WireBound.Basic
public import IsingI.Harnack.Graph

/-! The fields produced by a finite wire strength. The two boxes have
independent free ghost spins before interacting with the lattice. -/

@[expose] public section
noncomputable section
namespace IsingI.WireBound

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid

/-- A field of strength t on the part of the box present in the domain. -/
def boxField (t : ℝ) (T : Finset Site) (o : Site) (r : ℕ) (i : ↥T) : ℝ :=
  if i.val ∈ translate o (box r) then t else 0

/-- Magnetization with one positive box field, extended by zero off T. -/
def mag (t : ℝ) (T : Finset Site) (o : Site) (r : ℕ) (i : Site) : ℝ :=
  if hi : i ∈ T then
    DSS.mean (Harnack.coupling (graph T)) (boxField t T o r) ⟨i, hi⟩
  else 0

/-- Relative excess of the partition weight for equal signs. -/
def wire (t : ℝ) (T : Finset Site) (o p : Site) (r : ℕ) : ℝ :=
  let J := Harnack.coupling (graph T)
  let h₁ := boxField t T o r
  let h₂ := boxField t T p r
  (DSS.part J (h₁ + h₂) - DSS.part J (h₁ - h₂)) /
    (DSS.part J (h₁ + h₂) + DSS.part J (h₁ - h₂))

theorem boxField_nonneg {t : ℝ} (ht : 0 ≤ t) (T : Finset Site) (o : Site) (r : ℕ) :
    0 ≤ boxField t T o r :=
  fun _ => ite_nonneg ht le_rfl

theorem mag_of_mem (t : ℝ) {T : Finset Site} (o : Site) (r : ℕ) {i : Site} (hi : i ∈ T) :
    mag t T o r i = DSS.mean (Harnack.coupling (graph T)) (boxField t T o r) ⟨i, hi⟩ :=
  dite_eq_left hi

theorem mag_nonneg {t : ℝ} (ht : 0 ≤ t) (T : Finset Site) (o : Site) (r : ℕ) (i : Site) :
    0 ≤ mag t T o r i := by
  unfold mag
  split
  · exact DSS.mean_nonneg _ (Harnack.coupling_nonneg _) _ (boxField_nonneg ht _ _ _) _
  · exact le_rfl

end IsingI.WireBound
end
