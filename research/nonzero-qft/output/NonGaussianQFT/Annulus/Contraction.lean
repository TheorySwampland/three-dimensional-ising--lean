module

public import NonGaussianQFT.Annulus.Block
public import NonGaussianQFT.Annulus.ContractionMoment
public import NonGaussianQFT.Annulus.Mass
public import NonGaussianQFT.Annulus.Visit

/-! A uniform decrease of the surviving source mass in one shell. Flatness controls
the far endpoint weights in both moments, while the small-loss hypothesis keeps
one quarter of the unconditioned one-site mass. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid

private theorem source_count_lower (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (m : Mark) (x b : Site) (r : ℕ) (hf : m.Flat x b r) (hl : m.LossSmall ν x b r)
    {A : ℝ} (hA : 0 < A)
    (hm : 1 ≤ A * ∑ y ∈ sites x r, weight ν x r y * spinCorrelation ν (y - x)) :
    (1 / (4 * A)) * m.long x b ≤ sourceLimit x b (fun K => m.keep K * count ν x r K) := by
  have hL := m.long_nonneg ν h x b
  have hlo : 1 / A ≤ ∑ y ∈ sites x r, weight ν x r y * spinCorrelation ν (y - x) := by
    rw [div_le_iff₀ hA, mul_comm]
    exact hm
  rw [m.source_count ν h]
  calc
    _ = (1 / A) * (m.long x b / 4) := by ring
    _ ≤ (∑ y ∈ sites x r, weight ν x r y * spinCorrelation ν (y - x)) * (m.long x b / 4) :=
      mul_le_mul_of_nonneg_right hlo (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun y hy => ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _ _ _)
      have hflat := (hf.bounds ((radius_sites hy).2.trans (by omega))).1
      linarith only [hl y hy, mul_le_mul_of_nonneg_left hflat (ν.spinCorrelation_nonneg (y - x))]

/-- Sum one of the two possible visit orders by first bounding the mass at the
second visit, uniformly in the location of the first one. -/
private theorem ordered_mass_le (ν : CriticalState) (x : Site) (r : ℕ)
    {C : ℝ} (hC : 0 < C)
    (hm : ∀ z : Site, (∑ w ∈ sites x r, weight ν x r w * spinCorrelation ν (w - z)) ≤ C) :
    (∑ y ∈ sites x r, ∑ z ∈ sites x r, (weight ν x r y * spinCorrelation ν (y - x)) *
      (weight ν x r z * spinCorrelation ν (z - y))) ≤ C ^ 2 := by
  calc
    _ ≤ ∑ y ∈ sites x r, weight ν x r y * spinCorrelation ν (y - x) * C := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hm y)
        (mul_nonneg (weight_nonneg _ _ _ _) (ν.spinCorrelation_nonneg _))
    _ ≤ C ^ 2 := by
      rw [← Finset.sum_mul, sq]
      exact mul_le_mul_of_nonneg_right (hm x) hC.le

private theorem source_count_sq_upper (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (m : Mark) (x b : Site) (r : ℕ) (hf : m.Flat x b r)
    {C : ℝ} (hC : 0 < C)
    (hm : ∀ z : Site, (∑ w ∈ sites x r, weight ν x r w * spinCorrelation ν (w - z)) ≤ C) :
    sourceLimit x b (fun K => m.keep K * (count ν x r K) ^ 2) ≤
      (4 * C ^ 2) * m.long x b := by
  have hL := m.long_nonneg ν h x b
  let P (y z : Site) := (weight ν x r y * spinCorrelation ν (y - x)) *
    (weight ν x r z * spinCorrelation ν (z - y))
  have hP : (∑ y ∈ sites x r, ∑ z ∈ sites x r, P y z) ≤ C ^ 2 :=
    ordered_mass_le ν x r hC hm
  have hP' : (∑ y ∈ sites x r, ∑ z ∈ sites x r, P z y) ≤ C ^ 2 := by
    rw [Finset.sum_comm]
    exact hP
  have hvisit (y z : Site) (hz : z ∈ sites x r) :
      spinCorrelation ν (y - x) * spinCorrelation ν (z - y) * m.long z b ≤
        spinCorrelation ν (y - x) * spinCorrelation ν (z - y) * (2 * m.long x b) :=
    mul_le_mul_of_nonneg_left (hf.bounds ((radius_sites hz).2.trans (by omega))).2
      (mul_nonneg (ν.spinCorrelation_nonneg _) (ν.spinCorrelation_nonneg _))
  rw [m.source_count_sq ν h]
  calc
    _ ≤ (∑ y ∈ sites x r, ∑ z ∈ sites x r, (P y z + P z y)) * (2 * m.long x b) := by
      simp only [Finset.sum_mul]
      refine Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => ?_
      have hu := (m.second_le ν h x b y z).trans (add_le_add (hvisit y z hz) (hvisit z y hy))
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hu (weight_nonneg ν x r z))
        (weight_nonneg ν x r y)).trans_eq ?_
      dsimp only [P]
      ring
    _ ≤ (C ^ 2 + C ^ 2) * (2 * m.long x b) := by
      simp only [Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_right (add_le_add hP hP') (by positivity)
    _ = _ := by ring

/-- A uniform pair of moment bounds gives a uniform loss at a sufficiently small
fixed parameter. No division by the survival mass is needed. -/
private theorem exists_rate {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ L L' u v : ℝ,
      0 ≤ L → c * L ≤ u → v ≤ C * L →
      (∀ a : ℝ, 0 < a → a ≤ 1 → a * u ≤ 2 * (L - L') + a ^ 2 * v) →
      L' ≤ ρ * L := by
  let a := min 1 (c / (2 * C))
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have ha' : a ≤ 1 := min_le_left _ _
  have hsmall : a * (2 * C) ≤ c :=
    (le_div_iff₀ (by positivity : 0 < 2 * C)).mp (min_le_right _ _)
  let ε := min (1/2 : ℝ) (a * c / 4)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε' : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨1 - ε, sub_pos.mpr hε', sub_lt_self _ hε, ?_⟩
  intro L L' u v hL hu hv h
  have h₁ := (mul_le_mul_of_nonneg_left hu ha.le).trans (h a ha ha')
  have h₂ := mul_le_mul_of_nonneg_left hv (sq_nonneg a)
  have h₃ := mul_le_mul_of_nonneg_right hsmall (mul_nonneg ha.le hL)
  have h₄ := mul_le_mul_of_nonneg_right (show ε ≤ a * c / 4 from min_le_right _ _) hL
  linarith only [h₁, h₂, h₃, h₄]

/-- One shell contracts the avoidance-weighted source mass by a fixed factor whenever
the endpoint mass is flat and the loss from previously exposed marks is small. The
factor is independent of the marks, endpoints and shell radius. -/
theorem exists_step_contraction (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (m : Mark) (x b : Site) (r : ℕ), 0 < r →
      m.Flat x b r → m.LossSmall ν x b r →
      (m.union (step ν x r)).long x b ≤ ρ * m.long x b := by
  obtain ⟨A, hA, hlo⟩ := exists_mass_lower ν
  obtain ⟨C, hC, hup⟩ := exists_mass_upper ν
  obtain ⟨ρ, hp, hl, hρ⟩ := exists_rate (c := 1 / (4 * A)) (C := 4 * C ^ 2)
    (by positivity) (by positivity)
  refine ⟨ρ, hp, hl, ?_⟩
  intro m x b r hr hf hs
  exact hρ _ _ _ _ (m.long_nonneg ν h x b)
    (source_count_lower ν h m x b r hf hs hA (hlo x r hr))
    (source_count_sq_upper ν h m x b r hf hC (hup x r hr))
    (m.source_count_le_loss ν h x b r)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
