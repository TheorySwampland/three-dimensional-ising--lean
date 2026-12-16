module

public import UniqueCFT.Observation.TilingVolume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compatibility with the microscopic all-even sublattice. At mesh R
divisible by 4N, every macroscopic cell center is an even lattice site,
so reflecting the microscopic readout amounts to reflecting its site. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open MeasureTheory

/-- Double an integer label to obtain the actual even lattice site. -/
def evenIndex (w : Index) : Index := fun i => 2 * w i

/-- Half the microscopic site whose rescaled position is the center of z. -/
def centerLabel (N R k : ℕ) (z : Index) : Index := fun i =>
  (2 * z i + 1) * (2 : ℤ) ^ (k - 1) * ((R / (4 * N) : ℕ) : ℤ)

/-- Label of the even site sampling a physical point. Its cell extends by
one microscopic lattice spacing in each direction. -/
def sampleLabel (R : ℕ) (x : Space) : Index :=
  fun i => ⌊((R : ℝ) * x i + 1) / 2⌋

def sampleSite (R : ℕ) (x : Space) : Index := evenIndex (sampleLabel R x)

/-- Exclude microscopic half-open cell boundaries. -/
def OffSubgrid (R : ℕ) (x : Space) : Prop :=
  ∀ i, ∀ j : ℤ, (R : ℝ) * x i ≠ 2 * j - 1

variable {N R : ℕ} {x : Space}

theorem sampleSite_even (R : ℕ) (x : Space) (i : Fin 3) : Even (sampleSite R x i) :=
  ⟨sampleLabel R x i, two_mul _⟩

/-- The all-even field is sampled on cells of width 2/R centered at
the actual even sites. This bound fixes the convention at each face. -/
theorem sampleSite_bounds (R : ℕ) (x : Space) (i : Fin 3) :
    (sampleSite R x i : ℝ) - 1 ≤ (R : ℝ) * x i ∧
    (R : ℝ) * x i < (sampleSite R x i : ℝ) + 1 := by
  have hh := Int.floor_eq_iff.mp (show ⌊((R : ℝ) * x i + 1) / 2⌋ = sampleLabel R x i from rfl)
  unfold sampleSite evenIndex
  push_cast
  constructor <;> linarith

theorem center_alignment (hN : 0 < N) (hR : 4 * N ∣ R) (k : ℕ) (z : Index) (i : Fin 3) :
    (R : ℝ) * center (width N k) z i = (evenIndex (centerLabel N R k z) i : ℝ) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  have hr : (4 : ℝ) * N * ((R / (4 * N) : ℕ) : ℝ) = R := by
    exact_mod_cast Nat.mul_div_cancel' hR
  unfold center width evenIndex centerLabel
  generalize R / (4 * N) = Q at *
  push_cast
  rw [← hr]
  field_simp
  ring

theorem ae_offSubgrid (hR : 0 < R) : ∀ᵐ x : Space, OffSubgrid R x := by
  unfold OffSubgrid
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  filter_upwards [Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ))
    i ((2 * j - 1 : ℝ) / R)] with x hx
  intro he
  apply hx
  rw [eq_div_iff (by positivity : (R : ℝ) ≠ 0), mul_comm]
  exact he

theorem sampleLabel_reflect (hN : 0 < N) (hd : 4 * N ∣ R) (a : Fin 3)
    (k : ℕ) (z : Index) (hx : OffSubgrid R x) :
    sampleLabel R (reflect a (width N k) z x) =
      mirrorIndex a (centerLabel N R k z) (sampleLabel R x) := by
  funext i
  by_cases hi : i = a
  · have he := center_alignment hN hd k z i
    have hb := sampleSite_bounds R x i
    unfold sampleSite evenIndex at hb
    unfold evenIndex at he
    push_cast at he hb
    have hl := hb.1.lt_of_ne (hx i (sampleLabel R x i)).symm
    have ht : ((R : ℝ) * (2 * center (width N k) z i - x i) + 1) / 2 <
        ((2 * centerLabel N R k z i - sampleLabel R x i : ℤ) : ℝ) + 1 := by
      push_cast
      linarith
    change ⌊((R : ℝ) * reflect a (width N k) z x i + 1) / 2⌋ =
      mirrorIndex a (centerLabel N R k z) (sampleLabel R x) i
    rw [reflect, mirrorIndex, ite_eq_left hi, ite_eq_left hi, Int.floor_eq_iff]
    refine ⟨?_, ht⟩
    push_cast
    linarith
  · simp only [sampleLabel, reflect, mirrorIndex, ite_eq_right hi]

/-- On the actual lattice the site mirror has an all-even center. -/
theorem sampleSite_reflect (hN : 0 < N) (hd : 4 * N ∣ R) (a : Fin 3)
    (k : ℕ) (z : Index) (hx : OffSubgrid R x) :
    sampleSite R (reflect a (width N k) z x) =
      mirrorIndex a (evenIndex (centerLabel N R k z)) (sampleSite R x) := by
  unfold sampleSite
  rw [sampleLabel_reflect hN hd a k z hx]
  funext i
  unfold evenIndex mirrorIndex
  split <;> ring

/-- Reflection of the microscopic signal commutes with sampling up to a
single null set, independent of the spin configuration. -/
theorem ae_sampleSite_reflect (hN : 0 < N) (hR : 0 < R) (hd : 4 * N ∣ R)
    (a : Fin 3) (k : ℕ) (z : Index) :
    ∀ᵐ x : Space, sampleSite R (reflect a (width N k) z x) =
      mirrorIndex a (evenIndex (centerLabel N R k z)) (sampleSite R x) :=
  (ae_offSubgrid hR).mono fun _ hx => sampleSite_reflect hN hd a k z hx

end UniqueCFT.Observation.Tiling
end
