module

public import IsingI.Prefix.Visit
public import NonGaussianQFT.Annulus.Block
public import NonGaussianQFT.Annulus.Mass
public import NonGaussianQFT.Annulus.Loss

/-! Loss of the short factor and contraction of the long mass.
These arguments adapt NonGaussianQFT.Annulus.{ContractionMoment, Contraction,
Loss} to the source limits obtained under shell decay. -/

@[expose] public section
noncomputable section
open IsingI.Prefix

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid

variable (m : Mark) (ν : CriticalState) (h : VanishingShell ν)
    (x b : Site) (r : ℕ)

include h

private theorem sourceLimit_mul_count {F : Obs} (hf : LocalObs F) :
    sourceLimit x b (fun K => F K * count ν x r K) =
      ∑ y ∈ sites x r, weight ν x r y * sourceLimit x b (fun K => F K * visits y K) := by
  let H (y : Site) (K : Finset Site) := weight ν x r y * (F K * visits y K)
  have he (K : Finset Site) : F K * count ν x r K = ∑ y ∈ sites x r, H y K := by
    rw [count_eq_sum_visits, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [sourceLimit_sum_of_shell ν h x b (sites x r) H
    (fun y _ => (hf.mul (LocalObs.visits y)).const_mul _)]
  exact Finset.sum_congr rfl fun y _ =>
    sourceLimit_const_mul_of_shell ν h x b _ (hf.mul (LocalObs.visits y))

namespace Mark

/-- A count is a weighted sum of single visits. -/
theorem source_count_of_shell :
    sourceLimit x b (fun K => m.keep K * count ν x r K) =
      ∑ y ∈ sites x r, weight ν x r y * m.first x b y :=
  sourceLimit_mul_count ν h x b r m.localObs_keep

/-- In the second moment every pair of visited sites is counted, including coincident sites. -/
theorem source_count_sq_of_shell :
    sourceLimit x b (fun K => m.keep K * (count ν x r K) ^ 2) =
      ∑ y ∈ sites x r, ∑ z ∈ sites x r,
        weight ν x r y * (weight ν x r z * m.second x b y z) := by
  have hsq (K : Finset Site) :
      m.keep K * (count ν x r K) ^ 2 = m.keep K * count ν x r K * count ν x r K := by ring
  simp_rw [hsq]
  rw [sourceLimit_mul_count ν h x b r (m.localObs_keep.mul (count_local ν x r))]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hswap (K : Finset Site) :
      m.keep K * count ν x r K * visits y K = m.keep K * visits y K * count ν x r K :=
    mul_right_comm _ _ _
  simp_rw [hswap]
  rw [sourceLimit_mul_count ν h x b r (m.localObs_keep.mul (LocalObs.visits y)),
    Finset.mul_sum]
  simp only [second, mul_assoc]

/-- With probability one half the new step adds no marks. -/
theorem half_long_le_union_step_of_shell :
    m.long x b / 2 ≤ (m.union (step ν x r)).long x b := by
  rw [long, long, div_eq_mul_inv, ← sourceLimit_mul_const_of_shell ν h x b _ m.localObs_keep]
  apply sourceLimit_mono_of_shell ν h x b (m.localObs_keep.mul_const _) (localObs_keep _)
  intro K
  rw [keep_union]
  apply mul_le_mul_of_nonneg_left _ (m.keep_nonneg K)
  simpa only [one_div] using half_le_step_keep ν x r K

/-- The elementary exponential lower bound, integrated against the surviving source mass. -/
theorem source_count_le_loss_of_shell (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    a * sourceLimit x b (fun K => m.keep K * count ν x r K) ≤
      2 * (m.long x b - (m.union (step ν x r)).long x b) +
        a ^ 2 * sourceLimit x b (fun K => m.keep K * (count ν x r K) ^ 2) := by
  have h₁ := m.localObs_keep.mul (count_local ν x r)
  have h₂ := m.localObs_keep.mul ((count_local ν x r).comp (fun t => t ^ 2))
  have hd := m.localObs_keep.sub (m.union (step ν x r)).localObs_keep
  rw [long, long, ← sourceLimit_const_mul_of_shell ν h x b a h₁,
    ← sourceLimit_sub_of_shell ν h x b m.localObs_keep (m.union (step ν x r)).localObs_keep,
    ← sourceLimit_const_mul_of_shell ν h x b 2 hd, ← sourceLimit_const_mul_of_shell ν h x b (a ^ 2) h₂,
    ← sourceLimit_add_of_shell ν h x b (hd.const_mul 2) (h₂.const_mul _)]
  apply sourceLimit_mono_of_shell ν h x b (h₁.const_mul _) ((hd.const_mul _).add (h₂.const_mul _))
  intro K
  rw [keep_union]
  linarith only [mul_le_mul_of_nonneg_left (one_sub_step_keep_lower ν x r K a ha ha')
    (m.keep_nonneg K)]

end Mark

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid

private theorem source_count_lower (ν : CriticalState) (h : VanishingShell ν)
    (m : Mark) (x b : Site) (r : ℕ) (hf : m.Flat x b r) (hl : m.LossSmall ν x b r)
    {A : ℝ} (hA : 0 < A)
    (hm : 1 ≤ A * ∑ y ∈ sites x r, weight ν x r y * spinCorrelation ν (y - x)) :
    (1 / (4 * A)) * m.long x b ≤ sourceLimit x b (fun K => m.keep K * count ν x r K) := by
  have hL := m.long_nonneg_of_shell ν h x b
  have hlo : 1 / A ≤ ∑ y ∈ sites x r, weight ν x r y * spinCorrelation ν (y - x) := by
    rw [div_le_iff₀ hA, mul_comm]
    exact hm
  rw [m.source_count_of_shell ν h]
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

private theorem source_count_sq_upper (ν : CriticalState) (h : VanishingShell ν)
    (m : Mark) (x b : Site) (r : ℕ) (hf : m.Flat x b r)
    {C : ℝ} (hC : 0 < C)
    (hm : ∀ z : Site, (∑ w ∈ sites x r, weight ν x r w * spinCorrelation ν (w - z)) ≤ C) :
    sourceLimit x b (fun K => m.keep K * (count ν x r K) ^ 2) ≤
      (4 * C ^ 2) * m.long x b := by
  have hL := m.long_nonneg_of_shell ν h x b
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
  rw [m.source_count_sq_of_shell ν h]
  calc
    _ ≤ (∑ y ∈ sites x r, ∑ z ∈ sites x r, (P y z + P z y)) * (2 * m.long x b) := by
      simp only [Finset.sum_mul]
      refine Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => ?_
      have hu := (m.second_le_of_shell ν h x b y z).trans (add_le_add (hvisit y z hz) (hvisit z y hy))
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
theorem exists_step_contraction_of_shell (ν : CriticalState) (h : VanishingShell ν) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (m : Mark) (x b : Site) (r : ℕ), 0 < r →
      m.Flat x b r → m.LossSmall ν x b r →
      (m.union (step ν x r)).long x b ≤ ρ * m.long x b := by
  obtain ⟨A, hA, hlo⟩ := exists_mass_lower ν
  obtain ⟨C, hC, hup⟩ := exists_mass_upper ν
  obtain ⟨ρ, hp, hl, hρ⟩ := exists_rate (c := 1 / (4 * A)) (C := 4 * C ^ 2)
    (by positivity) (by positivity)
  refine ⟨ρ, hp, hl, ?_⟩
  intro m x b r hr hf hs
  exact hρ _ _ _ _ (m.long_nonneg_of_shell ν h x b)
    (source_count_lower ν h m x b r hf hs hA (hlo x r hr))
    (source_count_sq_upper ν h m x b r hf hC (hup x r hr))
    (m.source_count_le_loss_of_shell ν h x b r)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

namespace Grid

open Filter

/-- The unmarked one-visit identity in the infinite-volume limit. -/
theorem sourceLimit_visits_of_shell (ν : CriticalState) (h : VanishingShell ν)
    (x b y : Site) :
    sourceLimit x b (visits y) = spinCorrelation ν (y - x) * spinCorrelation ν (b - y) := by
  refine tendsto_nhds_unique (tendsto_source_of_shell ν h x b (LocalObs.visits y))
    (((tendsto_G ν x y).mul (tendsto_G ν y b)).congr' ?_)
  filter_upwards [eventually_ge_atTop ({x, b, y} : Finset Site)] with D hD
  exact (source_visits (hD (by simp)) (hD (by simp)) (hD (by simp))).symm

end Grid

namespace Annulus

/-- Under the flatness estimates for the preceding long masses, the relative
cost of a visit in a smaller shell is proportional to the ratio of radii.
Only the ordering of those radii is needed. -/
theorem exists_loss_of_le_of_shell (ν : CriticalState) (h : VanishingShell ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x b : Site) (r : ℕ → ℕ) (j : ℕ),
      (∀ l < j, (block ν x r l).Flat x b (r l)) →
      ∀ k : ℕ, 0 < k → (∀ l < j, k ≤ r l) → ∀ y ∈ sites x k,
      let m := block ν x r j
      spinCorrelation ν (y - x) * m.long y b - m.first x b y ≤
        C * spinCorrelation ν (y - x) *
          (∑ l ∈ Finset.range j, (block ν x r l).long x b * ((k : ℝ) / r l)) := by
  obtain ⟨C, hC, hcross⟩ := exists_mass_cross_of_le ν
  refine ⟨C, hC, ?_⟩
  intro x b r j hf k hk hr y hy
  dsimp only
  induction j with
  | zero =>
    have hkeep : (Mark.fixed ∅).keep = fun _ => 1 := by funext K; simp [Mark.keep]
    simp only [block_zero, Mark.long, Mark.first, hkeep, one_mul, Grid.sourceLimit_one_of_shell ν h,
      Grid.sourceLimit_visits_of_shell ν h, sub_self, Finset.range_zero, Finset.sum_empty, mul_zero, le_refl]
  | succ j ih =>
    have hprev := ih (fun l hl => hf l (Nat.lt_succ_of_lt hl))
      (fun l hl => hr l (Nat.lt_succ_of_lt hl))
    let m := block ν x r j
    let f (w : Site) := spinCorrelation ν (w - x) * spinCorrelation ν (y - w)
    have hkR := hr j (Nat.lt_succ_self j)
    have hy' : latticeRadius (y - x) ≤ 4 * r j := (radius_sites hy).2.trans (by omega)
    have hflat : m.long y b ≤ 2 * m.long x b := ((hf j (Nat.lt_succ_self j)).bounds hy').2
    have hcharge : (step ν x (r j)).charge f ≤
        C * ((k : ℝ) / r j) * spinCorrelation ν (y - x) / 2 :=
      (step_charge_le_half ν x (r j) f (fun w =>
        mul_nonneg (ν.spinCorrelation_nonneg _) (ν.spinCorrelation_nonneg _))).trans
        (div_le_div_of_nonneg_right (hcross x k (r j) hk hkR y hy) (by norm_num))
    have hinc : m.long y b * (step ν x (r j)).charge f ≤
        C * spinCorrelation ν (y - x) * (m.long x b * ((k : ℝ) / r j)) := by
      have hG := ν.spinCorrelation_nonneg (y - x)
      calc
        _ ≤ m.long y b * (C * ((k : ℝ) / r j) * spinCorrelation ν (y - x) / 2) :=
          mul_le_mul_of_nonneg_left hcharge (m.long_nonneg_of_shell ν h _ _)
        _ ≤ (2 * m.long x b) * (C * ((k : ℝ) / r j) * spinCorrelation ν (y - x) / 2) :=
          mul_le_mul_of_nonneg_right hflat (by positivity)
        _ = _ := by ring
    rw [block_succ, Finset.sum_range_succ, mul_add]
    exact (m.loss_le_of_shell ν h (step ν x (r j)) x b y).trans (add_le_add hprev hinc)

/-- Short-pair loss for blocks separated from the test shell by a factor of eight. -/
theorem exists_loss_of_shell (ν : CriticalState) (h : VanishingShell ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x b : Site) (r : ℕ → ℕ) (j : ℕ),
      (∀ l < j, (block ν x r l).Flat x b (r l)) →
      ∀ k : ℕ, 0 < k → (∀ l < j, 8 * k ≤ r l) → ∀ y ∈ sites x k,
      let m := block ν x r j
      spinCorrelation ν (y - x) * m.long y b - m.first x b y ≤
        C * spinCorrelation ν (y - x) *
          (∑ l ∈ Finset.range j, (block ν x r l).long x b * ((k : ℝ) / r l)) := by
  obtain ⟨C, hC, hbound⟩ := exists_loss_of_le_of_shell ν h
  refine ⟨C, hC, fun x b r j hf k hk hr => hbound x b r j hf k hk ?_⟩
  exact fun l hl => le_trans (by omega) (hr l hl)

end Annulus

end ConstructiveQFT.Model.Ising3D.ScalingLimit

end
