module

public import NonzeroQFT.OrderedProduct
public import Mathlib.Analysis.Convex.Basic

/-! Geometry of the delayed ordered tubes in (A37–A41). -/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace NonzeroQFT

open ConstructiveQFT.Model.Ising3D.ScalingLimit

local notation "Z" => (Fin 3 → ℂ)

private theorem convex_coordinateMarginTube (t : ℝ) :
    Convex ℝ {z : Z | t < coordinateTubeMargin 0 z} := by
  intro x hx y hy a b ha hb hab
  have h1 := abs_add_le (a * (x 1).im) (b * (y 1).im)
  have h2 := abs_add_le (a * (x 2).im) (b * (y 2).im)
  simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1 h2
  have hmargin : a * coordinateTubeMargin 0 x + b * coordinateTubeMargin 0 y ≤
      coordinateTubeMargin 0 (a • x + b • y) := by
    simp only [coordinateTubeMargin_zero, Pi.add_apply, Pi.smul_apply, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    linarith
  exact ((convex_Ioi (𝕜 := ℝ) t) hx hy ha hb hab).trans_le hmargin

private def orderedPointGapLinear {n : ℕ} (j : Fin n) : (Fin (n + 1) → Z) →ₗ[ℝ] Z :=
  LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => Z) j.succ -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => Z) j.castSucc

private theorem orderedGapTube_eq_iInter (n : ℕ) (t : ℝ) :
    orderedGapTube n t = ⋂ j : Fin n, (fun z => z j) ⁻¹' {z | t < coordinateTubeMargin 0 z} := by
  ext z
  simp [orderedGapTube]

theorem isOpen_orderedGapTube (n : ℕ) (t : ℝ) : IsOpen (orderedGapTube n t) := by
  rw [orderedGapTube_eq_iInter]
  exact isOpen_iInter_of_finite fun j =>
    (isOpen_lt continuous_const continuous_spectralTubeMargin).preimage (continuous_apply j)

theorem isOpen_orderedPointTube (n : ℕ) (t : ℝ) : IsOpen (orderedPointTube n t) := by
  change IsOpen ({z : Fin (n + 1) → Z | t / 2 < coordinateTubeMargin 0 (z 0)} ∩
    orderedPointGap ⁻¹' orderedGapTube n t)
  exact (isOpen_lt continuous_const (continuous_spectralTubeMargin.comp (continuous_apply 0))).inter
    ((isOpen_orderedGapTube n t).preimage (by unfold orderedPointGap; fun_prop))

theorem convex_orderedGapTube (n : ℕ) (t : ℝ) : Convex ℝ (orderedGapTube n t) := by
  rw [orderedGapTube_eq_iInter]
  exact convex_iInter fun j => (convex_coordinateMarginTube t).linear_preimage
    (LinearMap.proj (φ := fun _ : Fin n => Z) j)

theorem convex_orderedPointTube (n : ℕ) (t : ℝ) : Convex ℝ (orderedPointTube n t) := by
  have h₀ := (convex_coordinateMarginTube (t / 2)).linear_preimage
    (LinearMap.proj (φ := fun _ : Fin (n + 1) => Z) 0)
  have hgap : Convex ℝ (⋂ j : Fin n, orderedPointGapLinear j ⁻¹'
      {z | t < coordinateTubeMargin 0 z}) :=
    convex_iInter fun j => (convex_coordinateMarginTube t).linear_preimage (orderedPointGapLinear j)
  convert h₀.inter hgap using 1
  ext z
  simp [orderedPointTube, orderedGapTube, orderedPointGap, orderedPointGapLinear]

theorem antitone_orderedGapTube (n : ℕ) : Antitone (orderedGapTube n) :=
  fun _ _ ht _ hz j => ht.trans_lt (hz j)

theorem antitone_orderedPointTube (n : ℕ) : Antitone (orderedPointTube n) :=
  fun _ _ ht _ hz => ⟨(div_le_div_of_nonneg_right ht (by norm_num)).trans_lt hz.1,
    antitone_orderedGapTube n ht hz.2⟩

private theorem exists_pos_lt_all {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, t < f i := by
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, t < f i :=
    Filter.eventually_all.mpr fun i => nhdsWithin_le_nhds (Iio_mem_nhds (hf i))
  exact (eventually_mem_nhdsWithin.and h).exists

theorem exists_pos_mem_orderedGapTube {n : ℕ} {z : Fin n → Z} (hz : z ∈ orderedGapTube n 0) :
    ∃ t > 0, z ∈ orderedGapTube n t :=
  exists_pos_lt_all (fun j => coordinateTubeMargin 0 (z j)) hz

theorem exists_pos_mem_orderedPointTube {n : ℕ} {z : Fin (n + 1) → Z}
    (hz : z ∈ orderedPointTube n 0) : ∃ t > 0, z ∈ orderedPointTube n t := by
  obtain ⟨t, ht, hgap⟩ := exists_pos_mem_orderedGapTube hz.2
  have h₀ : 0 < coordinateTubeMargin 0 (z 0) := by simpa using hz.1
  refine ⟨min t (coordinateTubeMargin 0 (z 0)), lt_min ht h₀, ?_, ?_⟩
  · exact ((div_le_div_of_nonneg_right (min_le_right t _) (by norm_num)).trans_lt (by linarith))
  · exact antitone_orderedGapTube n (min_le_left _ _) hgap

theorem orderedGapTube_zero_eq_iUnion (n : ℕ) :
    orderedGapTube n 0 = ⋃ (t : ℝ) (_ : 0 < t), orderedGapTube n t := by
  ext z
  simp only [mem_iUnion]
  constructor
  · intro hz
    obtain ⟨t, ht, hzt⟩ := exists_pos_mem_orderedGapTube hz
    exact ⟨t, ht, hzt⟩
  · rintro ⟨_, ht, hz⟩
    exact antitone_orderedGapTube n ht.le hz

theorem orderedPointTube_zero_eq_iUnion (n : ℕ) :
    orderedPointTube n 0 = ⋃ (t : ℝ) (_ : 0 < t), orderedPointTube n t := by
  ext z
  simp only [mem_iUnion]
  constructor
  · intro hz
    obtain ⟨t, ht, hzt⟩ := exists_pos_mem_orderedPointTube hz
    exact ⟨t, ht, hzt⟩
  · rintro ⟨_, ht, hz⟩
    exact antitone_orderedPointTube n ht.le hz

theorem mem_orderedGapTube_real {n : ℕ} {t : ℝ} {r : Fin n → Fin 3 → ℝ} :
    (fun j i => (r j i : ℂ)) ∈ orderedGapTube n t ↔ ∀ j, t < r j 0 := by
  simp [orderedGapTube, coordinateTubeMargin_zero]

theorem mem_orderedPointTube_real {n : ℕ} {t : ℝ} {r : Fin (n + 1) → Fin 3 → ℝ} :
    (fun j i => (r j i : ℂ)) ∈ orderedPointTube n t ↔
      t / 2 < r 0 0 ∧ ∀ j : Fin n, t < r j.succ 0 - r j.castSucc 0 := by
  simp [orderedPointTube, orderedGapTube, orderedPointGap, coordinateTubeMargin_zero, Pi.sub_apply]

/-- Every delayed gap tube contains a complex ball about a real configuration. -/
theorem exists_orderedGapTube_real_ball (n : ℕ) (t : ℝ) :
    ∃ r : Fin n → Fin 3 → ℝ, ∃ ε > 0,
      Metric.ball (fun j i => (r j i : ℂ)) ε ⊆ orderedGapTube n t := by
  refine ⟨fun _ => Pi.single 0 (|t| + 1), Metric.isOpen_iff.mp (isOpen_orderedGapTube n t) _ ?_⟩
  rw [mem_orderedGapTube_real]
  intro j
  simpa using (le_abs_self t).trans_lt (lt_add_one |t|)

/-- Every delayed point tube contains a complex ball about a real configuration. -/
theorem exists_orderedPointTube_real_ball (n : ℕ) (t : ℝ) :
    ∃ r : Fin (n + 1) → Fin 3 → ℝ, ∃ ε > 0,
      Metric.ball (fun j i => (r j i : ℂ)) ε ⊆ orderedPointTube n t := by
  let r : Fin (n + 1) → Fin 3 → ℝ := fun j => Pi.single 0 ((j.val + 1 : ℝ) * (|t| + 1))
  refine ⟨r, Metric.isOpen_iff.mp (isOpen_orderedPointTube n t) _ ?_⟩
  rw [mem_orderedPointTube_real]
  have ht := (le_abs_self t).trans_lt (lt_add_one |t|)
  constructor
  · simp [r]
    linarith [abs_nonneg t]
  · intro j
    simp [r]
    convert ht using 1
    ring

end NonzeroQFT
