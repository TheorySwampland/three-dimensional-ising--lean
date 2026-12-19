module

public import StressTensor.IsingIII.Conservation.Contact.Word

/-! # Matrix representation of arbitrary finite local readings -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

variable {N m : ℕ} {a : Site N} {t : ZMod N} {F : Reading}

/-- Time is counted from the earliest layer in the support of the reading. -/
def length (m : ℕ) := 2*m + 1

def reach (m : ℕ) := m + length m

def center (m : ℕ) (t : ZMod N) (a : Site N) : Point N := (t + m, a)

def clock (m : ℕ) (p : Loc) := (p 0 + (m : ℤ)).toNat

theorem clock_lt {p : Loc} (hp : p ∈ cube m) : clock m p < length m := by
  have := mem_cube.mp hp 0
  unfold clock length
  omega

theorem clock_cast {p : Loc} (hp : p ∈ cube m) (t : ZMod N) :
    t + clock m p = t + m + (wrap N p).1 := by
  have := mem_cube.mp hp 0
  rw [clock, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_add, Int.cast_natCast]
  rw [add_assoc, add_comm ((p 0 : ℤ) : ZMod N)]
  rfl

theorem offset_mem {p : Loc} (hp : p ∈ cube m) (a : Site N) :
    a + (wrap N p).2 ∈ patch a m :=
  ⟨near_iff_offset.mpr ⟨p 1, mem_cube.mp hp 1, rfl⟩,
   near_iff_offset.mpr ⟨p 2, mem_cube.mp hp 2, rfl⟩⟩

abbrev Pattern (m : ℕ) := ↥(cube m) → Bool

def restrictTo (m : ℕ) (σ : State) : Pattern m := fun p => σ p.val

def realize (m : ℕ) (η : Pattern m) : State := fill m (fun _ => false) η

/-- The indicator for a single time section of a finite pattern. -/
def sectionTest (a : Site N) (η : Pattern m) (j : ℕ) : Layer N :=
  fun x => if ∀ p : ↥(cube m), clock m p.val = j → x (a + (wrap N p.val).2) = η p
    then 1 else 0

theorem sectionTest_local (a : Site N) (η : Pattern m) (j : ℕ) :
    LayerLocal a m (sectionTest a η j) := by
  intro x y he
  unfold sectionTest
  have h (p : ↥(cube m)) := he (offset_mem p.property a)
  simp only [h]

theorem portion_section (a : Site N) (η : Pattern m) (t : ZMod N) (X : Path N) :
    portion (length m) (sectionTest a η) t X =
      if restrictTo m (sample (center m t a) X) = η then 1 else 0 := by
  have eval (p : ↥(cube m)) :
      X (t + clock m p.val) (a + (wrap N p.val).2) =
        restrictTo m (sample (center m t a) X) p := by
    rw [clock_cast p.property]
    rfl
  rw [portion]
  split
  next h =>
    apply Finset.prod_eq_one
    intro j _
    refine ite_eq_left ?_
    intro p he
    subst j
    rw [eval, h]
  next h =>
    obtain ⟨p, hp⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (clock_lt p.property))
    exact ite_eq_right (fun he => hp ((eval p).symm.trans (he p rfl)))

theorem Reads.expansion (h : Reads (cube m) F) (t : ZMod N) (a : Site N) (X : Path N) :
    F (sample (center m t a) X) = ∑ η : Pattern m,
      F (realize m η) * portion (length m) (sectionTest a η) t X := by
  simp only [portion_section, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq]
  apply h
  intro p hp
  simp [realize, fill, restrictTo, hp]

variable [NeZero N] {β : ℝ} {g : Test N}

/-- Finite matrix representing a reading at any time, with the origin
of its word at the earliest layer. -/
def Slice.insert (L : Slice N β) (m : ℕ) (F : Reading) (a : Site N) : Op (Site N) :=
  ∑ η : Pattern m, (F (realize m η) : ℂ) • L.word (length m) (sectionTest a η)

theorem Slice.insert_confined (L : Slice N β) (hN : 1 < N) (m : ℕ) (F : Reading) (a : Site N) :
    Confined (patch a (reach m)) (L.insert m F a) := by
  apply Confined.sum
  intro η _
  exact (L.word_confined hN _ (sectionTest_local a η)).smul _

theorem Slice.pair_insert (L : Slice N β) (hN : 1 < N) (hL : length m ≤ N)
    (h : Reads (cube m) F) (hg : Avoids g t (length m) a (reach m)) :
    L.pair t g (L.insert m F a) =
      (total β (fun X => factors g X * F (sample (center m t a) X)) : ℂ) := by
  rw [Slice.insert, L.pair_sum]
  have he : (fun X => factors g X * F (sample (center m t a) X)) =
      fun X => ∑ η : Pattern m, F (realize m η) *
        (factors g X * portion (length m) (sectionTest a η) t X) := by
    funext X
    rw [h.expansion, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he, total_sum β _ (fun η X => F (realize m η) *
    (factors g X * portion (length m) (sectionTest a η) t X)), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [L.pair_smul, L.word_pair hN hL (sectionTest_local a η) hg,
    total_scale β (F (realize m η)), Complex.ofReal_mul]

end StressTensor.IsingIII.Conservation.Lattice
