module

public import UniqueCFT.Lattice.ExternalField.PlaneStrip
public import UniqueCFT.Lattice.ExternalField.Separated
public import UniqueCFT.Lattice.Record.Odds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Odds cost of one layer in a rectangular shell

At height scale `h`, cut each strip parallel to a side into intervals
of length `h`. Inverting the rotated coordinates puts each piece inside
a fixed multiple of the separation distance. The logarithmic costs
therefore add up to at most a constant times `1 + max l t / h`.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.PlaneShell

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Mixing Record

private theorem strip_radius {ω : Circle × ℂ} {h : ℝ}
    {i j : Site} {R : ℕ} (hR : h ≤ 64 * (R : ℝ))
    (hi : 0 ≤ i 0) (hj : 0 ≤ j 0) (hi' : H i ≤ 2 * h) (hj' : H j ≤ 2 * h)
    (hxy : |X ω i - X ω j| ≤ 30 * h ∧ |Y ω i - Y ω j| ≤ 30 * h) :
    latticeRadius (i - j) ≤ 5760 * R := by
  obtain ⟨hx, hy⟩ := hxy
  have hz : |H i - H j| ≤ 30 * h := by
    have h₁ : 0 ≤ H i := abs_nonneg _
    have h₂ : 0 ≤ H j := abs_nonneg _
    rw [abs_le]
    constructor <;> linarith only [hi', hj', h₁, h₂]
  have hb : (latticeRadius (i - j) : ℝ) ≤ 5760 * (R : ℝ) := by
    linarith only [radius_le_three ω hi hj hx hy hz, hR]
  exact_mod_cast hb

private theorem strip_power {L h A : ℝ} {m : ℕ} (hL : 0 ≤ L) (hh : 0 < h) (hA : 1 ≤ A)
    (hcard : (m : ℝ) ≤ 124 * (1 + L / h)) :
    A ^ m ≤ Real.exp (124 * (Real.log A + 1) * (1 + L / h)) := by
  have hp := zero_lt_one.trans_le hA
  have hr := div_nonneg hL hh.le
  conv_lhs => rw [← Real.exp_log hp, ← Real.exp_natCast_mul]
  rw [Real.exp_le_exp]
  have hb := mul_le_mul_of_nonneg_right hcard (Real.log_nonneg hA)
  linarith only [hb, hr]

/-- Only the count and horizontal diameter of the covering cells enter
this estimate. It applies to any shape admitting such a cover. -/
theorem exists_layer_bound_of_cells (ν : CriticalState) :
    ∃ b C : ℝ, 1 ≤ b ∧ 0 < C ∧
    ∀ (n : ℕ) (ω : Circle × ℂ) (L h : ℝ), 0 ≤ L → b ≤ h →
    ∀ {ι : Type*} [Fintype ι] (inCell : ι → Site → Prop),
      (Fintype.card ι : ℝ) ≤ 124 * (1 + L / h) →
      (∀ k i j, inCell k i → inCell k j →
        |X ω i - X ω j| ≤ 30 * h ∧ |Y ω i - Y ω j| ≤ 30 * h) →
    ∀ S T : Finset ↥(box n), (∀ i ∈ S, 0 ≤ i.val 0) → (∀ i ∈ S, H i.val ≤ 2 * h) →
      (∀ i ∈ S, ∃ k, inCell k i.val) →
      (∀ i ∈ S, ∀ j ∈ T, h ≤ 32 * (latticeRadius (j.val - i.val) : ℝ)) →
      BackgroundBound S T (Real.exp (C * (1 + L / h))) := by
  obtain ⟨b, A, hb, hA, hbound⟩ := exists_separated_crossRatio ν 5760 (by decide)
  have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have hlog := Real.log_nonneg hA
  refine ⟨32 * (b : ℝ), 124 * (Real.log A + 1), by linarith only [hb'], by positivity, ?_⟩
  intro n ω L h hL hh' ι _ inCell hcard hxy S T hi hH hr hfar
  have hh : 0 < h := by linarith only [hb', hh']
  let R := ⌊h / 32⌋₊
  have hR : b ≤ R := Nat.le_floor (by linarith only [hh'])
  have hr' : 1 ≤ (R : ℝ) := by exact_mod_cast hb.trans hR
  have hhR : h ≤ 64 * (R : ℝ) := by
    have hlt : h / 32 < (R : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hlt, hr']
  have hd : ∀ i ∈ S, ∀ j ∈ T, R ≤ latticeRadius (j.val - i.val) := by
    intro i hi' j hj
    have hle : (R : ℝ) ≤ h / 32 := Nat.floor_le (by positivity)
    have hxy : (R : ℝ) ≤ (latticeRadius (j.val - i.val) : ℝ) := by
      linarith only [hle, hfar i hi' j hj]
    exact_mod_cast hxy
  have hST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hsi hti
    have hz : latticeRadius (i.val - i.val) ≤ 0 :=
      mem_box_iff_latticeRadius_le.mp (by simp [box]; rfl)
    have hzero := (hd i hsi i hti).trans hz
    omega
  let P := fun p : ι => S.filter fun i => inCell p i.val
  have hp : ∀ p, P p ⊆ S := fun _ => Finset.filter_subset _ _
  have hc : ∀ i ∈ S, ∃ p ∈ Finset.univ, i ∈ P p := by
    intro i hsi
    obtain ⟨p, hpi⟩ := hr i hsi
    exact ⟨p, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hsi, hpi⟩⟩
  have hw : ∀ p, ∀ g, CrossRatioBound (blockWeight (boxJ n) g (P p) T) A := by
    intro p
    have hex : ∃ o : Site, ∀ i ∈ P p, latticeRadius (i.val - o) ≤ 5760 * R := by
      rcases (P p).eq_empty_or_nonempty with he | ⟨j, hj⟩
      · exact ⟨0, by simp [he]⟩
      refine ⟨j.val, ?_⟩
      intro i hpi
      exact strip_radius hhR (hi i (hp p hpi)) (hi j (hp p hj))
        (hH i (hp p hpi)) (hH j (hp p hj)) (hxy p _ _ (Finset.mem_filter.mp hpi).2 (Finset.mem_filter.mp hj).2)
    obtain ⟨o, ho⟩ := hex
    exact hbound (box n) o R hR (P p) T ho (fun i hpi => hd i (hp p hpi))
  have hupper := strip_power hL hh hA hcard
  refine ⟨(one_le_pow₀ hA).trans hupper, fun g => ?_⟩
  have hprod := crossRatioBound_of_cover (boxJ n) g S T hST Finset.univ P (fun _ => A)
    (fun p _ => hp p) hc (fun _ _ => zero_le_one.trans hA) (fun p _ => hw p)
  rw [Finset.prod_const, Finset.card_univ] at hprod
  exact hprod.mono (blockWeight_nonneg _ _ _ _) hupper

/-- A fixed lattice cutoff suffices for every shell layer and every
position and orientation of the rectangle. -/
theorem exists_layer_bound (ν : CriticalState) :
    ∃ b C : ℝ, 1 ≤ b ∧ 0 < C ∧
    ∀ (n : ℕ) (ω : Circle × ℂ) (x y l t h : ℝ), 0 ≤ l → 0 ≤ t → b ≤ h →
    ∀ S T : Finset ↥(box n), (∀ i ∈ S, 0 ≤ i.val 0) → (∀ i ∈ S, H i.val ≤ 2 * h) →
      (∀ i ∈ S, |r ω x y l t i.val| ≤ 15 * h) →
      (∀ i ∈ S, ∀ j ∈ T, h ≤ 32 * (latticeRadius (j.val - i.val) : ℝ)) →
      BackgroundBound S T (Real.exp (C * (1 + max l t / h))) := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_layer_bound_of_cells.{0} ν
  refine ⟨b, C, hb, hC, ?_⟩
  intro n ω x y l t h' hl _ hh S T hi hH hr hfar
  have hp := zero_lt_one.trans_le (hb.trans hh)
  exact h n ω _ h' (hl.trans (le_max_left l t)) hh (inStrip ω x y l t h')
    (strip_count hl hp t) (fun _ _ _ h₁ h₂ => h₁.width h₂) S T hi hH
    (fun i hsi => exists_strip hp (hr i hsi)) hfar

end UniqueCFT.PlaneShell
end
