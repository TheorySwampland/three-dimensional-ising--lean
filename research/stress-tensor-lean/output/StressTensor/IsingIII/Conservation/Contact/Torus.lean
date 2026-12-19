module

public import StressTensor.IsingIII.Conservation.Contact.Definition
public import StressTensor.IsingIII.Conservation.Definition
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

/-! A periodic sample has one spin configuration on each time slice.
Restriction to a cube is by addition modulo the period in each axis. -/

abbrev Point (N : ℕ) := ZMod N × Site N
abbrev Path (N : ℕ) := ZMod N → Cfg (Site N)

variable {N : ℕ}

def wrap (N : ℕ) (x : Loc) : Point N :=
  (x 0, x 1, x 2)

def atPoint (X : Path N) (p : Point N) : Bool := X p.1 p.2

def sample (a : Point N) (X : Path N) : State :=
  fun x => atPoint X (a + wrap N x)

def block (a : Point N) (m : ℕ) : Set (Point N) :=
  {p | ∃ x ∈ cube m, p = a + wrap N x}

def Observes (S : Set (Point N)) (G : Path N → ℝ) : Prop :=
  ∀ X Y, (∀ p ∈ S, atPoint X p = atPoint Y p) → G X = G Y

def pathWeight [NeZero N] (β : ℝ) (X : Path N) : ℝ :=
  Real.exp (β * ∑ t, (energy (X t) +
    ∑ p, spin (X t p) * spin (X (t + 1) p)))

def total [NeZero N] (β : ℝ) (G : Path N → ℝ) : ℝ :=
  ∑ X, G X * pathWeight β X

@[simp] theorem wrap_zero (N : ℕ) : wrap N 0 = 0 := by simp [wrap]

theorem wrap_add (N : ℕ) (x y : Loc) : wrap N (x + y) = wrap N x + wrap N y := by
  ext <;> simp [wrap]

theorem wrap_sub (N : ℕ) (x y : Loc) : wrap N (x - y) = wrap N x - wrap N y := by
  ext <;> simp [wrap]

theorem mem_cube {x : Loc} {m : ℕ} :
    x ∈ cube m ↔ ∀ i, -(m : ℤ) ≤ x i ∧ x i ≤ m := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]

theorem cube_mono {m n : ℕ} (h : m ≤ n) : cube m ⊆ cube n := by
  intro x hx
  rw [mem_cube] at hx ⊢
  intro i
  have := hx i
  omega

theorem add_cube {x y : Loc} {m n : ℕ} (hx : x ∈ cube m) (hy : y ∈ cube n) :
    x + y ∈ cube (m+n) := by
  rw [mem_cube] at hx hy ⊢
  intro i
  have := hx i
  have := hy i
  simp only [Pi.add_apply]
  omega

theorem sub_cube {x y : Loc} {m n : ℕ} (hx : x ∈ cube m) (hy : y ∈ cube n) :
    x - y ∈ cube (m+n) := by
  rw [mem_cube] at hx hy ⊢
  intro i
  have := hx i
  have := hy i
  simp only [Pi.sub_apply]
  omega

theorem axis_mem (i : Fin 3) : axis i ∈ cube 1 := by
  rw [mem_cube]
  intro j
  by_cases e : j = i <;> simp [axis, e]

theorem short_int_eq {x y : ℤ} {m : ℕ} (hN : 2 * m < N)
    (hx : -(m : ℤ) ≤ x ∧ x ≤ m) (hy : -(m : ℤ) ≤ y ∧ y ≤ m)
    (h : (x : ZMod N) = y) : x = y := by
  have he : ((x - y : ℤ) : ZMod N) = 0 := by rw [Int.cast_sub, h, sub_self]
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  have hlt : |x - y| < (N : ℤ) := by rw [abs_lt]; omega
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))

theorem wrap_inj {m : ℕ} {x y : Loc} (hN : 2 * m < N) (hx : x ∈ cube m)
    (hy : y ∈ cube m) (he : wrap N x = wrap N y) : x = y := by
  funext i
  apply short_int_eq hN (mem_cube.mp hx i) (mem_cube.mp hy i)
  fin_cases i
  · exact congrArg Prod.fst he
  · exact congrArg (fun p : Point N => p.2.1) he
  exact congrArg (fun p : Point N => p.2.2) he

theorem translate_sample (a : Point N) (F : Reading) (p : Loc) (X : Path N) :
    translate p F (sample a X) = F (sample (a + wrap N p) X) := by
  unfold translate
  apply congrArg F
  funext x
  simp only [sample, wrap_add, add_assoc]

end StressTensor.IsingIII.Conservation.Lattice
