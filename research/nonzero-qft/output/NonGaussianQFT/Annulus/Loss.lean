module

public import NonGaussianQFT.Annulus.Block
public import NonGaussianQFT.Annulus.Mass
public import NonGaussianQFT.Annulus.Visit

/-! Loss in the short two-point factor through a block of outer shells.
Every step is charged to its own marks with the preceding long mass. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

namespace Grid

open Filter

/-- With no forbidden marks, switching at a visit splits the source mass
into two ordinary two-point functions. -/
theorem source_visits {D : Finset Site} {x b y : Site}
    (hx : x ∈ D) (hb : b ∈ D) (hy : y ∈ D) :
    source D x b (visits y) = G D x y * G D y b := by
  have he (K : Finset ↥D) :
      y ∈ K.map (Function.Embedding.subtype _) ↔ (⟨y, hy⟩ : ↥D) ∈ K :=
    Finset.mem_map' _ (a := (⟨y, hy⟩ : ↥D))
  rw [source_of_mem hx hb, G_of_mem hx hy, G_of_mem hy hb]
  simp only [visits, he, RandomCurrent.Graph.sourced_visit, RandomCurrent.Graph.corrIn,
    Finset.mem_univ, and_self, ite_true]

/-- The unmarked one-visit identity in the infinite-volume limit. -/
theorem sourceLimit_visits (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (x b y : Site) :
    sourceLimit x b (visits y) = spinCorrelation ν (y - x) * spinCorrelation ν (b - y) := by
  refine tendsto_nhds_unique (tendsto_source ν h x b (LocalObs.visits y))
    (((tendsto_G ν x y).mul (tendsto_G ν y b)).congr' ?_)
  filter_upwards [eventually_ge_atTop ({x, b, y} : Finset Site)] with D hD
  exact (source_visits (hD (by simp)) (hD (by simp)) (hD (by simp))).symm

end Grid

namespace Annulus

/-- Under the flatness estimates for the preceding long masses, the relative
cost of a visit in a smaller shell is proportional to the ratio of radii.
Only the ordering of those radii is needed. -/
theorem exists_loss_of_le (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν) :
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
    simp only [block_zero, Mark.long, Mark.first, hkeep, one_mul, Grid.sourceLimit_one ν h,
      Grid.sourceLimit_visits ν h, sub_self, Finset.range_zero, Finset.sum_empty, mul_zero, le_refl]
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
          mul_le_mul_of_nonneg_left hcharge (m.long_nonneg ν h _ _)
        _ ≤ (2 * m.long x b) * (C * ((k : ℝ) / r j) * spinCorrelation ν (y - x) / 2) :=
          mul_le_mul_of_nonneg_right hflat (by positivity)
        _ = _ := by ring
    rw [block_succ, Finset.sum_range_succ, mul_add]
    exact (m.loss_le ν h (step ν x (r j)) x b y).trans (add_le_add hprev hinc)

/-- Short-pair loss for blocks separated from the test shell by a factor of eight. -/
theorem exists_loss (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x b : Site) (r : ℕ → ℕ) (j : ℕ),
      (∀ l < j, (block ν x r l).Flat x b (r l)) →
      ∀ k : ℕ, 0 < k → (∀ l < j, 8 * k ≤ r l) → ∀ y ∈ sites x k,
      let m := block ν x r j
      spinCorrelation ν (y - x) * m.long y b - m.first x b y ≤
        C * spinCorrelation ν (y - x) *
          (∑ l ∈ Finset.range j, (block ν x r l).long x b * ((k : ℝ) / r l)) := by
  obtain ⟨C, hC, hbound⟩ := exists_loss_of_le ν h
  refine ⟨C, hC, fun x b r j hf k hk hr => hbound x b r j hf k hk ?_⟩
  exact fun l hl => le_trans (by omega) (hr l hl)

end Annulus
end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
