module

public import UniqueCFT.Lattice.Contact.Peak
public import UniqueCFT.Lattice.Contact.Walk

/-! A single centered difference at each lattice point controls motion
on a parity class via the doubled lattice walk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.Harnack

variable {o z : Site} {s L t₀ : ℕ} {A b : ℝ} {f : Site → ℝ}

/-- The central difference at a fixed scale uses a common upper bound
on the correlations in a larger cube. -/
def StepBound (f : Site → ℝ) (o : Site) (s L t₀ : ℕ) (A : ℝ) : Prop :=
  ∀ w, latticeRadius (w - o) ≤ 3 * s →
    ∀ t : ℕ, t₀ ≤ t → 0 < t → L * t ≤ s →
    ∀ M : ℝ, 0 ≤ M → (∀ y, latticeRadius (y - w) ≤ L * t → f y ≤ M) →
    ∀ i : Fin 3, |f (w + Pi.single i 1) - f (w - Pi.single i 1)| ≤ A / (t : ℝ) * M

/-- The walk to a point of the doubled cube uses at most three times
the unscaled radius in two-step increments. -/
theorem stride_bound {r : ℕ} {u : Site} (hu : u ∈ box r) (hb : 0 ≤ b)
    (h : ∀ w, latticeRadius (w - z) ≤ 2 * r → ∀ i : Fin 3,
      |f (w + Pi.single i 1) - f (w - Pi.single i 1)| ≤ b) :
    |f (stride z u) - f z| ≤ 3 * (r : ℝ) * b := by
  have hp : SameParity (stride z u) z := by intro i; unfold stride; omega
  have h₀ : latticeRadius (z - z) ≤ 2 * r := by simp [latticeRadius]
  have hw := walk_bound hb h (stride_radius hu) h₀ hp
  have hd : (latticeRadius (stride z u - z) : ℝ) ≤ 2 * (r : ℝ) := by
    exact_mod_cast stride_radius hu
  linarith only [hw, mul_le_mul_of_nonneg_right hd hb]

theorem StepBound.persistence (h : StepBound f o s L t₀ A)
    (hf : ∀ i, 0 ≤ f i) (hA : 0 ≤ A) {a : ℕ}
    (ha : 0 < a) (ha₀ : t₀ ≤ a) (ha' : 48 * A ≤ a) :
    PeakPersistence f o s (L * a + 3) := by
  intro z hz r hr hsize hlocal u hu
  let t := a * r
  have ht : 0 < t := Nat.mul_pos ha hr
  have ht₀ : t₀ ≤ t := ha₀.trans (Nat.le_mul_of_pos_right a hr)
  have hroom : L * t + 3 * r ≤ s := by rwa [Nat.add_mul, Nat.mul_assoc] at hsize
  have hb := hf z
  have hd : |f (stride z u) - f z| ≤ 3 * (r : ℝ) * (A / (t : ℝ) * (8 * f z)) := by
    refine stride_bound hu (by positivity) ?_
    intro w hw' i
    have hnear : latticeRadius (w - z) ≤ 3 * r := by omega
    have hw : latticeRadius (w - o) ≤ 3 * s := by
      have htri := radius_triangle w z o
      omega
    have hm (y) (hy : latticeRadius (y - w) ≤ L * t) : f y ≤ 8 * f z := by
      apply hlocal
      rw [Nat.add_mul, Nat.mul_assoc]
      exact (radius_triangle y w z).trans (Nat.add_le_add hy hnear)
    exact h w hw t ht₀ ht (by omega) _ (by positivity) hm i
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have ha'' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hh : 3 * (r : ℝ) * (A / (t : ℝ) * (8 * f z)) ≤ f z / 2 := by
    simp only [t, Nat.cast_mul]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right ha' hb]
  linarith only [(abs_le.mp (hd.trans hh)).1]

theorem StepBound.exists_persistence (h : StepBound f o s L t₀ A)
    (hf : ∀ i, 0 ≤ f i) (hA : 0 ≤ A) :
    PeakPersistence f o s (L * (t₀ + ⌈48 * A⌉₊ + 1) + 3) := by
  apply h.persistence hf hA (by omega) (by omega)
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))

end UniqueCFT.Contact
end
