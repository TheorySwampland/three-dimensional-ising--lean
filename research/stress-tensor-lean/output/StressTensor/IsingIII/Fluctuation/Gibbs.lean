module

public import StressTensor.IsingIII.Fluctuation.Locality
public import NonzeroQFT.FreeState
import Mathlib.Tactic.Positivity

/-! Conditional block weights in a free cube. Their ratios are determined
by incident bonds. The estimates hold for every real inverse temperature
and every radius, even for changes meeting the boundary of the cube. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Fluctuation

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (freeBoxMass freeBoxLaw extendBoxConfig freeBoxWeight_sum_pos eventually_subset_box)

variable {r : ℕ} {p q : Site} {S U : Finset Site}

/-- The restriction of a change to the finite configuration space. -/
def boxToggle (S : Finset Site) (σ : BoxConfig r) (x : ↥(box r)) : Bool :=
  if x.val ∈ S then !(σ x) else σ x

theorem boxToggle_invol (S : Finset Site) : Function.Involutive (boxToggle (r := r) S) := by
  intro σ
  funext x
  by_cases hx : x.val ∈ S <;> simp [boxToggle, hx]

theorem extend_boxToggle (h : S ⊆ box r) (σ : BoxConfig r) :
    extendBoxConfig (boxToggle S σ) = toggle S (extendBoxConfig σ) := by
  funext x
  change (if hx : x ∈ box r then boxToggle S σ ⟨x, hx⟩ else false) =
    if x ∈ S then !(if hx : x ∈ box r then σ ⟨x, hx⟩ else false)
    else (if hx : x ∈ box r then σ ⟨x, hx⟩ else false)
  by_cases hx : x ∈ box r
  · simp [hx, boxToggle]
  · have h' : x ∉ S := fun hS => hx (h hS)
    simp [hx, h']

private theorem boxToggle_comm (S U : Finset Site) (σ : BoxConfig r) :
    boxToggle S (boxToggle U σ) = boxToggle U (boxToggle S σ) := by
  funext x
  by_cases hx : x.val ∈ S <;> by_cases hy : x.val ∈ U <;> simp [boxToggle, hx, hy]

private theorem free_spin_le (σ : BoxConfig r) (x : Site) : |localSpin .free σ x| ≤ 1 := by
  unfold localSpin
  split
  · split <;> simp
  · simp

private theorem fixed_spin (σ : BoxConfig r) {x : Site} (hx : x ∉ S) :
    localSpin .free (boxToggle S σ) x = localSpin .free σ x := by
  simp [localSpin, boxToggle, hx]

private def star (σ : BoxConfig r) (x : Site) : ℝ :=
  localSpin .free σ x * ∑ i : Fin 3, localSpin .free σ (x + Pi.single i 1)

private theorem star_le (σ : BoxConfig r) (x : Site) : |star σ x| ≤ 3 := by
  rw [star, abs_mul]
  have hs : |∑ i : Fin 3, localSpin .free σ (x + Pi.single i 1)| ≤ 3 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum (fun i _ => free_spin_le σ (x + Pi.single i 1))).trans
      (by simp)
  exact (mul_le_mul (free_spin_le σ x) hs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem star_fixed (hS : inside p S) {x : Site} (hx : ¬near p x) (σ : BoxConfig r) :
    star (boxToggle S σ) x = star σ x := by
  rw [star, star, fixed_spin σ (outside hS hx (close_self x))]
  congr 1
  exact Finset.sum_congr rfl fun i _ => fixed_spin σ (outside hS hx (close_step x i))

private def energy (σ : BoxConfig r) : ℝ := ∑ x : ↥(box r), star σ x.val

private theorem free_weight (β : ℝ) (σ : BoxConfig r) :
    weight β .free σ = Real.exp (β * energy σ) := by
  have hz (y : Site) :
      (if y ∈ box r then 0 else localSpin .free σ y) = 0 := by
    by_cases hy : y ∈ box r <;> simp [hy, localSpin]
  simp only [weight, hz, add_zero, energy, star]

private theorem energy_difference (hpq : apart p q) (hS : inside p S) (hU : inside q U)
    (σ : BoxConfig r) :
    energy (boxToggle S (boxToggle U σ)) - energy (boxToggle U σ) =
      energy (boxToggle S σ) - energy σ := by
  rw [← neg_sub, ← neg_sub (energy σ), neg_inj]
  simp only [energy, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply local_difference _ _ (boxToggle_comm S U) (fun τ => star τ x.val) _ σ
  exact (hpq.disjoint x.val).imp (star_fixed hS) (star_fixed hU)

private theorem energy_bound (hS : inside p S) (σ : BoxConfig r) :
    |energy (boxToggle S σ) - energy σ| ≤ ((box 2).card : ℝ) * 6 := by
  classical
  let F := Finset.univ.filter (fun x : ↥(box r) => near p x.val)
  have hF : F.card ≤ (box 2).card := by
    apply Finset.card_le_card_of_injOn (fun x => x.val - p)
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      apply Fintype.mem_piFinset.mpr
      intro i
      exact Finset.mem_Icc.mpr (abs_le.mp (h i))
    · intro x _ y _ he
      exact Subtype.ext (sub_left_inj.mp he)
  let f (x : ↥(box r)) := star (boxToggle S σ) x.val - star σ x.val
  have he : ∑ x ∈ F, f x = ∑ x, f x := by
    apply Finset.sum_filter_of_ne
    intro x _ hn
    by_contra hx
    exact hn (sub_eq_zero.mpr (star_fixed hS hx σ))
  rw [energy, energy, ← Finset.sum_sub_distrib]
  change |∑ x, f x| ≤ _
  rw [← he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ F, (6 : ℝ) := by
      refine Finset.sum_le_sum fun x _ => (abs_sub _ _).trans ?_
      exact (add_le_add (star_le _ _) (star_le _ _)).trans (by norm_num)
    _ = (F.card : ℝ) * 6 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hF) (by norm_num)

theorem mass_pos (β : ℝ) (σ : BoxConfig r) : 0 < freeBoxMass β σ :=
  div_pos (Real.exp_pos _) (freeBoxWeight_sum_pos β r)

theorem sum_mass (β : ℝ) (r : ℕ) : ∑ σ : BoxConfig r, freeBoxMass β σ = 1 := by
  rw [show (fun σ : BoxConfig r => freeBoxMass β σ) =
    fun σ => weight β .free σ / ∑ τ : BoxConfig r, weight β .free τ from rfl,
    ← Finset.sum_div]
  exact div_self (freeBoxWeight_sum_pos β r).ne'

private theorem mass_ratio (β : ℝ) (τ σ : BoxConfig r) :
    freeBoxMass β τ / freeBoxMass β σ = Real.exp (β * (energy τ - energy σ)) := by
  change weight β .free τ / (∑ ρ : BoxConfig r, weight β .free ρ) /
    (weight β .free σ / ∑ ρ : BoxConfig r, weight β .free ρ) = _
  rw [div_div_div_cancel_right₀ (show (∑ ρ : BoxConfig r, weight β .free ρ) ≠ 0 from
    (freeBoxWeight_sum_pos β r).ne'), free_weight, free_weight, mul_sub, Real.exp_sub]

/-- An explicit uniform upper bound for the Radon–Nikodym ratios. -/
def ratioBound (β : ℝ) : ℝ := Real.exp (|β| * ((box 2).card * 6))

theorem ratio_le (β : ℝ) (hS : inside p S) (σ : BoxConfig r) :
    freeBoxMass β (boxToggle S σ) / freeBoxMass β σ ≤ ratioBound β := by
  rw [mass_ratio, ratioBound, Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (energy_bound hS σ) (abs_nonneg _)

/-- Factorization across separated blocks, in likelihood-ratio form. -/
theorem ratio_fixed (β : ℝ) (hpq : apart p q) (hS : inside p S) (hU : inside q U)
    (σ : BoxConfig r) :
    freeBoxMass β (boxToggle S (boxToggle U σ)) / freeBoxMass β (boxToggle U σ) =
      freeBoxMass β (boxToggle S σ) / freeBoxMass β σ := by
  rw [mass_ratio, mass_ratio, energy_difference hpq hS hU]

end StressTensor.IsingIII.Fluctuation
end
