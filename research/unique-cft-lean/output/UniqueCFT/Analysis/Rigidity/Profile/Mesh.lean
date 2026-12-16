module

public import UniqueCFT.Analysis.Rigidity.Profile.Jet
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The lower corner of a physical mesh cell. A bounded displacement
in mesh units also bounds the displacement of its physical corner. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter
open scoped Topology

variable {ι J : Type*} {b n m : ℕ} {x y : Point ι} {z : Grid ι}

def cell (b n : ℕ) (x : Point ι) : Grid ι := fun i => ⌊(b:ℝ)^n*x i⌋

def site (b n : ℕ) (z : Grid ι) : Point ι := fun i => (z i : ℝ)/(b:ℝ)^n

theorem base_pos (hb : 2 ≤ b) : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)

theorem mesh_zero (hb : 2 ≤ b) : Tendsto (fun n : ℕ => ((b:ℝ)^n)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < b) : (1:ℝ) < b)
    ).inv_tendsto_atTop

theorem cell_bounds (b n : ℕ) (x : Point ι) (i : ι) :
    (cell b n x i : ℝ) ≤ (b:ℝ)^n*x i ∧
    (b:ℝ)^n*x i < (cell b n x i : ℝ)+1 :=
  ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

theorem cell_site (hb : 2 ≤ b) (n : ℕ) (z : Grid ι) : cell b n (site b n z) = z := by
  funext i
  rw [cell,site,mul_div_cancel₀ _ (pow_ne_zero _ (base_pos hb).ne'),Int.floor_intCast]

theorem cell_nested (hb : 2 ≤ b) (x : Point ι) (n : ℕ) :
    Block (b-1) (b • cell b n x) (cell b (n+1) x) := by
  intro i
  obtain ⟨ha,hu⟩ := cell_bounds b n x i
  obtain ⟨ha',hu'⟩ := cell_bounds b (n+1) x i
  rw [pow_succ',mul_assoc] at ha' hu'
  simp only [Pi.smul_apply]
  rw [nsmul_eq_mul,Nat.cast_sub (show 1 ≤ b by omega),Nat.cast_one]
  have hl : (b:ℤ)*cell b n x i < cell b (n+1) x i+1 := by
    exact_mod_cast (mul_le_mul_of_nonneg_left ha (base_pos hb).le).trans_lt hu'
  have hh : cell b (n+1) x i < (b:ℤ)*(cell b n x i+1) := by
    exact_mod_cast ha'.trans_lt (mul_lt_mul_of_pos_left hu (base_pos hb))
  rw [mul_add,mul_one] at hh
  constructor <;> omega

def mesh (hb : 2 ≤ b) (u : J → Point ι) : Tower ι J b where
  node j n := cell b n (u j)
  base := hb
  nested j := cell_nested hb (u j)

variable [Fintype ι]

theorem Band.site_dist (hb : 2 ≤ b) (h : Band m (cell b n x) z) :
    dist (site b n z) x ≤ ((m:ℝ)+1)/(b:ℝ)^n := by
  have hp := pow_pos (base_pos hb) n
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  obtain ⟨hl,hu⟩ := cell_bounds b n x i
  have h₁ : (cell b n x i:ℝ) - m ≤ z i := by exact_mod_cast (h i).1
  have h₂ : (z i:ℝ) ≤ (cell b n x i:ℝ) + m := by exact_mod_cast (h i).2
  rw [site,Real.dist_eq,abs_le]
  constructor <;> field_simp <;> linarith only [h₁,hu,h₂,hl]

theorem site_cell_dist (hb : 2 ≤ b) (n : ℕ) (x : Point ι) :
    dist (site b n (cell b n x)) x ≤ ((b:ℝ)^n)⁻¹ := by
  simpa only [Nat.cast_zero,zero_add,one_div] using
    Band.site_dist (n := n) (x := x) hb (Band.refl 0 (cell b n x))

theorem cell_band (b n : ℕ) (x y : Point ι) :
    Band (⌈(b:ℝ)^n*dist x y⌉₊ + 1) (cell b n x) (cell b n y) := by
  let m := ⌈(b:ℝ)^n*dist x y⌉₊
  have hm : (b:ℝ)^n*dist x y ≤ m := Nat.le_ceil _
  intro i
  have hh := (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i)
    (by positivity : 0 ≤ (b:ℝ)^n)).trans hm
  rw [Real.dist_eq,←abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^n),←abs_mul,mul_sub] at hh
  obtain ⟨ha,hb⟩ := cell_bounds b n x i
  obtain ⟨hc,hd⟩ := cell_bounds b n y i
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  have h₁ : (cell b n x i : ℝ) - ((m:ℝ)+1) ≤ cell b n y i := by linarith only [ha,hd,hu]
  have h₂ : (cell b n y i : ℝ) ≤ (cell b n x i:ℝ) + ((m:ℝ)+1) := by linarith only [hb,hc,hl]
  change cell b n x i - ((m+1:ℕ):ℤ) ≤ cell b n y i ∧
    cell b n y i ≤ cell b n x i + ((m+1:ℕ):ℤ)
  constructor
  · exact_mod_cast h₁
  exact_mod_cast h₂

end UniqueCFT.Rigidity.Profile
end
