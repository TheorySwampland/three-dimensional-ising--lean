module

public import UniqueCFT.Entropy.SweepTile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Upper bound for an annulus by a finite family of tangent rectangles.
The number of windows can depend on the large radius. The entropy cost
of excess coverage is estimated by area, including overlaps. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Filter Metric
open scoped Real
variable {S : Finset Site → ℝ} {b r w L ε : ℝ} {n : ℕ} {A : Set ℂ}

theorem window_empty : Window (∅ : Set ℂ) := ⟨MeasurableSet.empty, Bornology.isBounded_empty⟩

theorem average_empty (h₀ : S ∅ = 0) : average S ∅ = 0 := by
  have he (ω : Circle × ℂ) : sites ω ∅ = ∅ := by
    ext i
    simp only [mem_sites window_empty.bounded, notMem_empty, Finset.notMem_empty]
  simp [average,he,h₀]

theorem average_biUnion_le {ι : Type*} (h : Submodular S)
    (h₀ : S ∅ = 0) (hp : ∀ t, 0 ≤ S t) (T : Finset ι) (F : ι → Set ℂ)
    (hw : ∀ i ∈ T, Window (F i)) :
    Window (⋃ i ∈ T, F i) ∧ average S (⋃ i ∈ T, F i) ≤ ∑ i ∈ T, average S (F i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa [average_empty h₀] using window_empty
  | @insert i T hi ih =>
    obtain ⟨hu,he⟩ := ih (fun _ hj => hw _ (Finset.mem_insert_of_mem hj))
    have hi' := hw i (Finset.mem_insert_self _ _)
    have h1 := average_submodular h hi' hu
    have h2 := average_nonneg hp (F i ∩ ⋃ j ∈ T, F j)
    rw [Finset.set_biUnion_insert,Finset.sum_insert hi]
    exact ⟨hi'.union hu,by linarith only [he,h1,h2]⟩

theorem average_le_cover {ι : Type*} (h : Submodular S)
    (h₀ : S ∅ = 0) (hp : ∀ t, 0 ≤ S t) (hb : SiteBound S b) (ha : Window A)
    (T : Finset ι) (F : ι → Set ℂ) (hw : ∀ i ∈ T, Window (F i))
    (hA : A ⊆ ⋃ i ∈ T, F i) :
    average S A ≤ ∑ i ∈ T, average S (F i) +
      ((∑ i ∈ T, volume.real (F i)) - volume.real A) * b := by
  obtain ⟨hu,he⟩ := average_biUnion_le h h₀ hp T F hw
  have h1 := average_abs_sub_le hb ha hu
  rw [sdiff_eq_empty.mpr hA, measureReal_empty, zero_add,
    measureReal_sdiff hA ha.measurable hu.bounded.measure_lt_top.ne] at h1
  have h2 := mul_le_mul_of_nonneg_right (measureReal_biUnion_finset_le (μ := volume) T F)
    ((abs_nonneg _).trans (hb 0 ∅))
  linarith only [he,(abs_le.mp h1).2,h2]

/-- The circle at radius n times this unit has circumference n*(L-1). -/
def radiusUnit (L : ℝ) : ℝ := (L-1)/(2*π)
def testRadius (L : ℝ) (n : ℕ) : ℝ := radiusUnit L * n

theorem radiusUnit_pos (hL : 1 < L) : 0 < radiusUnit L :=
  div_pos (sub_pos.mpr hL) (mul_pos (by norm_num) Real.pi_pos)

theorem testRadius_pos (hL : 1 < L) (hn : 0 < n) : 0 < testRadius L n :=
  mul_pos (radiusUnit_pos hL) (by exact_mod_cast hn)

theorem eventually_tile_cover (L w : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ball (0 : ℂ) (testRadius L n + w) \ ball 0 (testRadius L n) ⊆
        ⋃ k ∈ Finset.Icc 1 n, tile (testRadius L n) w L ε (tileAngle n k) := by
  have hπ := Real.pi_pos
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (eventually_ge_atTop (2*w*π)),
    ht.eventually (eventually_gt_atTop (L*π/(4*ε)))] with n hn hw hδ
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h1 : (testRadius L n + w) * (π/n) ≤ L/2 := by
    unfold testRadius radiusUnit
    field_simp
    linarith only [hw]
  have h2 : (testRadius L n + w) * (π/n)^2 / 2 < ε := by
    rw [pow_two, ← mul_assoc]
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (div_pos hπ hn').le) (by norm_num : (0:ℝ) ≤ 2))
    rw [div_lt_iff₀ (by linarith : 0 < 4*ε)] at hδ
    field_simp
    linarith only [hδ]
  intro z hz
  obtain ⟨k,hk,ha⟩ := exists_tileAngle hn z
  exact mem_iUnion₂.mpr ⟨k,hk,mem_tile_of_angle hn hz ha h1 h2⟩

theorem eventually_annulus_bound (h : Submodular S) (hs : TranslationInvariant S)
    (h₀ : S ∅ = 0) (hp : ∀ t, 0 ≤ S t) (hb : SiteBound S b)
    (hL : 1 < L) (hw : 0 < w) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      average S (ball 0 (testRadius L n + w) \ ball 0 (testRadius L n)) ≤
        n * (stripCost S (w+ε) L + (w + L*ε)*b) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_tile_cover L w hε] with n hn hA
  have ha := (window_ball 0 (testRadius L n + w)).sdiff (window_ball 0 (testRadius L n))
  have hi := average_le_cover h h₀ hp hb ha (Finset.Icc 1 n)
    (fun k => tile (testRadius L n) w L ε (tileAngle n k)) (fun _ _ => window_tile _ _ _ _ _) hA
  have hL' := zero_lt_one.trans hL
  simp only [average_tile hs, area_tile _ _ hw.le hL'.le hε.le, Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, area_shell (testRadius_pos hL hn).le hw.le] at hi
  have he : (n : ℝ) * (L * (w + ε)) - w * (π * (2 * testRadius L n + w)) =
      n * (w + L*ε) - π*w^2 := by
    unfold testRadius radiusUnit
    field_simp
    ring
  rw [he] at hi
  have hn' := mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg w))
    ((abs_nonneg _).trans (hb 0 ∅))
  linarith only [hi,hn']

end UniqueCFT.Entropy.Sweep
end
