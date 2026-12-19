module

public import StressTensor.IsingIII.Covariance.Template.Average.Decay
import NonzeroQFT.EuclideanCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A strictly positive moving limit rules out uniform smallness after
any fixed finite list of lattice averages. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance.Template.Average

open Filter QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius latticeRadius_cast translationSite norm_latticePoint_translationSite_sub_le)
open scoped Topology

variable {f : Site → ℝ} {y : Point 2} {L : ℝ}

/-- The moving limit controls a whole neighborhood for every sufficiently
small mesh. Otherwise insert bad samples in a single moving family. -/
theorem positive_near (hL : 0 < L)
    (h : ∀ p : ℝ → Site, Tendsto (fun a => latticePoint a (p a)) (𝓝[>] 0) (𝓝 y) →
      Tendsto (fun a => f (p a) / a ^ 6) (𝓝[>] 0) (𝓝 L)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, 0 < a → a < δ → ∀ x : Site,
      ‖latticePoint a x - y‖ < δ → L / 2 ≤ f x / a ^ 6 := by
  classical
  by_contra hn
  obtain ⟨d, _, hd, hd0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have bad (n : ℕ) : ∃ a : ℝ, 0 < a ∧ a < d n ∧ ∃ x : Site,
      ‖latticePoint a x - y‖ < d n ∧ f x / a ^ 6 < L / 2 := by
    by_contra he
    exact hn ⟨d n, hd n, fun a ha ha' x hx =>
      le_of_not_gt fun hl => he ⟨a, ha, ha', x, hx, hl⟩⟩
  choose u hu hu' x hx hx' using bad
  have hu0 : Tendsto u atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun n => (hu n).le) (fun n => (hu' n).le) hd0,
      Eventually.of_forall hu⟩
  let p (a : ℝ) := if ha : a ∈ Set.range u then x ha.choose else translationSite a y
  have hp : Tendsto (fun a => latticePoint a (p a)) (𝓝[>] 0) (𝓝 y) := by
    have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hd0.eventually_lt_const hε)
    have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ n ∈ Finset.range N, a < u n :=
      (eventually_all_finset _).mpr fun n _ => ht.eventually_lt_const (hu n)
    filter_upwards [hsmall, ht.eventually_lt_const hε, self_mem_nhdsWithin] with a hs he ha
    rw [dist_eq_norm_sub]
    by_cases hm : a ∈ Set.range u
    · have hle : N ≤ hm.choose := le_of_not_gt fun hn' =>
        (hs _ (Finset.mem_range.mpr hn')).ne hm.choose_spec.symm
      have hh := (hx _).trans (hN _ hle)
      rw [hm.choose_spec] at hh
      simpa only [p, dite_eq_left hm] using hh
    rw [show p a = translationSite a y by simp only [p, dite_eq_right hm]]
    exact (norm_latticePoint_translationSite_sub_le ha y).trans_lt he
  obtain ⟨n, hn'⟩ := (hu0.eventually ((h p hp).eventually_const_lt (half_lt_self hL))).exists
  have hm : u n ∈ Set.range u := Set.mem_range_self n
  have hh := hx' hm.choose
  rw [hm.choose_spec] at hh
  simp only [p, dite_eq_left hm] at hn'
  exact hh.not_ge hn'.le

private theorem mesh_offset {t : ℝ} (ht : 0 < t) {n b : ℕ} (hn : 0 < n)
    {z : Site} (hz : latticeRadius z ≤ b * n) :
    t / n + ‖latticePoint (t / n) z‖ ≤ t * ((b : ℝ) + 1) := by
  have hs : latticePoint (t / n) z = (t / n) • latticePoint 1 z := by
    funext i
    simp [latticePoint]
  have hle : (latticeRadius z : ℝ) ≤ (b : ℝ) * n := by exact_mod_cast hz
  have he : ‖latticePoint 1 z‖ = (latticeRadius z : ℝ) := (latticeRadius_cast z).symm
  rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he]
  calc
    _ ≤ t + t / n * ((b : ℝ) * n) :=
      add_le_add (div_le_self ht.le (Nat.one_le_cast.mpr hn))
        (mul_le_mul_of_nonneg_left hle (by positivity))
    _ = _ := by field_simp; ring

/-- A window with fixed directions and scale n stays inside the positive
physical neighborhood at mesh t/n for a sufficiently small fixed t. -/
theorem not_decay (hy : y ≠ 0) (hL : 0 < L)
    (h : ∀ p : ℝ → Site, Tendsto (fun a => latticePoint a (p a)) (𝓝[>] 0) (𝓝 y) →
      Tendsto (fun a => f (p a) / a ^ 6) (𝓝[>] 0) (𝓝 L)) : ¬ Decay 6 f := by
  rintro ⟨v, R, hd⟩
  obtain ⟨δ, hδ, hp⟩ := positive_near hL h
  have hy' := norm_pos_iff.mpr hy
  obtain ⟨t, ht, ht'⟩ := exists_between
    (show 0 < min (‖y‖ / ((R : ℝ) + 1)) (δ / ((reach v : ℝ) + 1)) by positivity)
  have hr : t * ((R : ℝ) + 1) < ‖y‖ := (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp ht').1
  have hv : t * ((reach v : ℝ) + 1) < δ :=
    (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp ht').2
  have hb : 0 < L / 2 * t ^ 6 := by positivity
  obtain ⟨n, hn, hsmall⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (hd _ (half_pos hb))).exists
  let a := t / (n : ℝ)
  let x := translationSite a y
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < δ :=
    (div_le_self ht.le (Nat.one_le_cast.mpr hn)).trans_lt
      ((le_mul_of_one_le_right ht.le (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans_lt hv)
  have hx : ‖latticePoint a x - y‖ ≤ a := norm_latticePoint_translationSite_sub_le ha y
  have hfar : R * n ≤ latticeRadius x := by
    apply le_of_not_gt
    intro hlt
    have hnorm := norm_le_norm_sub_add y (latticePoint a x)
    rw [norm_sub_rev] at hnorm
    exact hr.not_ge (hnorm.trans ((add_le_add hx le_rfl).trans (mesh_offset ht hn hlt.le)))
  have hw : L / 2 * a ^ 6 ≤ window v n f x := by
    refine le_window v hn fun z hz => (le_div_iff₀ (pow_pos ha 6)).mp (hp a ha ha' _ ?_)
    have he : latticePoint a (x + z) = latticePoint a x + latticePoint a z := by
      funext i
      simp [latticePoint, mul_add]
    rw [he, add_sub_right_comm]
    exact (norm_add_le _ _).trans_lt
      (((add_le_add hx le_rfl).trans (mesh_offset ht hn hz)).trans_lt hv)
  have hlo : L / 2 * t ^ 6 ≤ (n : ℝ) ^ 6 * |window v n f x| := by
    calc
      _ = (n : ℝ) ^ 6 * (L / 2 * a ^ 6) := by
        rw [mul_left_comm ((n : ℝ) ^ 6), ← mul_pow, mul_div_cancel₀ _ (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw.trans (le_abs_self _)) (by positivity)
  exact (half_lt_self hb).not_ge (hlo.trans (hsmall x hfar))

end StressTensor.IsingIII.Covariance.Template.Average
