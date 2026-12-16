module

public import IsingI.Prefix.Visit
public import NonGaussianQFT.Annulus.TransportKeep
public import NonGaussianQFT.Annulus.MovePin
import NonGaussianQFT.Sliding.Difference
import NonGaussianQFT.Annulus.BudgetBlock
import NonGaussianQFT.Annulus.Mass

/-! Control of endpoint motion in the marked source experiment.
This adapts NonGaussianQFT.Annulus.{Move, TransportCount, TransportKeep,
Transport} to the source limits obtained under shell decay. -/

@[expose] public section
noncomputable section
open IsingI.Prefix

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Sliding

/-- The first forward drop controls all subsequent drops of a convex sequence. -/
private theorem right_drop {a : ℕ → ℝ} (h : Antitone (dec a)) (m k : ℕ) :
    a m - a (m + k) ≤ (k : ℝ) * dec a m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd := h (Nat.le_add_right m k)
    rw [← Nat.add_assoc, Nat.cast_succ]
    change a (m + k) - a (m + k + 1) ≤ dec a m at hd
    linarith only [ih, hd]

/-- The interval contains both displaced axial heights and the maximum
possible ℓ¹ separation of the two different sites. -/
private theorem axial_variation (ν : CriticalState) {s n r : ℕ}
    (hs : 0 < s) (hn : s ≤ 4 * n) (hr : 64 * r ≤ s) :
    axialCorrelation ν (2*n - 2*r) - axialCorrelation ν (2*n + 3*r) ≤
      40 * ((r : ℝ) / s) * axialCorrelation ν n := by
  let a := axialCorrelation ν
  have hc : Antitone (dec a) := by
    apply dec_antitone
    intro m
    simp only [dec, a]
    linarith only [ν.axial_convex m]
  let k := n - 2*r
  have hsk : (s : ℝ) ≤ 8 * k := by exact_mod_cast (show s ≤ 8*k by omega)
  have hd : 0 ≤ dec a (n+k) := sub_nonneg.mpr (ν.axial_antitone (Nat.le_succ _))
  have hstep : (s : ℝ) * dec a (n+k) ≤ 8 * a n := by
    calc
      _ ≤ 8 * k * dec a (n+k) := mul_le_mul_of_nonneg_right hsk hd
      _ ≤ 8 * a n := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((interval_drop hc n k).trans
          (sub_le_self _ (ν.spinCorrelation_nonneg _))) (by norm_num)
  rw [show 2*n - 2*r = n+k by omega, show 2*n + 3*r = n+k + 5*r by omega]
  refine (right_drop hc (n+k) (5*r)).trans ?_
  push_cast
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hs)
  calc
    _ = 5 * (r : ℝ) * (s * dec a (n+k)) := by ring
    _ ≤ 5 * (r : ℝ) * (8 * a n) := mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = _ := by
      change _ = (s : ℝ) * (40 * ((r : ℝ) / s) * a n)
      field_simp
      ring

private theorem coordinate_le (z : Site) (j : Fin 3) : (z j).natAbs ≤ latticeRadius z :=
  Finset.le_sup (f := fun k => (z k).natAbs) (Finset.mem_univ _)

/-- The displacement costs at most three times its radius in ℓ¹ distance. -/
private theorem sum_height_le (i : Fin 3) (x z : Site) :
    ∑ j, ((reflectSite i x - (x - reflectSite i z)) j).natAbs ≤
      2 * (x i).natAbs + 3 * latticeRadius z := by
  calc
    _ ≤ ∑ j : Fin 3, ((if j = i then 2 * (x i).natAbs else 0) + latticeRadius z) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj := coordinate_le z j
      by_cases h : j = i
      · subst j
        simp only [Pi.sub_apply, reflectSite_apply, Function.update_self, ↓reduceIte]
        omega
      · simp [reflectSite_apply, h, hj]
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Bound the squared difference in the reflection pairing, with the
diagonal covariance at the original point as the reference. -/
private theorem difference_le (ν : CriticalState) {s : ℕ} (hs : 0 < s) (i : Fin 3)
    (x : Site) (hx : (s : ℤ) ≤ 4 * x i) (z : Site) (hz : 64 * latticeRadius z ≤ s) :
    pin ν i (x - reflectSite i z) + pin ν i x -
        2 * spinCorrelation ν (reflectSite i x - (x - reflectSite i z)) ≤
      80 * ((latticeRadius z : ℝ) / s) * axialCorrelation ν (x i).natAbs := by
  let n := (x i).natAbs
  let r := latticeRadius z
  have h₁ : pin ν i (x - reflectSite i z) ≤ axialCorrelation ν (2*n - 2*r) := by
    rw [pin_eq_axial]
    apply ν.axial_antitone
    have hi := coordinate_le z i
    simp only [Pi.sub_apply, reflectSite_apply, Function.update_self]
    omega
  have h₂ : pin ν i x ≤ axialCorrelation ν (2*n - 2*r) := by
    rw [pin_eq_axial]
    exact ν.axial_antitone (Nat.sub_le _ _)
  have h₃ : axialCorrelation ν (2*n + 3*r) ≤
      spinCorrelation ν (reflectSite i x - (x - reflectSite i z)) :=
    (ν.axial_antitone (sum_height_le i x z)).trans (ν.axial_le_spinCorrelation _)
  have h₄ := axial_variation ν hs (n := n) (by omega) hz
  dsimp only [n, r] at h₁ h₂ h₃ h₄
  linarith only [h₁, h₂, h₃, h₄]

/-- A small displacement of the unmarked endpoint has a square-root
cost. The possible contacts with marked sites contribute their pin weights. -/
theorem exists_survivalLimit_move_of_shell (ν : CriticalState) (h : VanishingShell ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ (i : Fin 3) (x : Site), (s : ℤ) ≤ 4 * x i →
      ∀ z : Site, 64 * latticeRadius z ≤ s → ∀ W : Finset Site, (∀ w ∈ W, (s : ℤ) ≤ 8 * w i) →
        |Grid.survivalLimit W x (reflectSite i x - z) - Grid.survivalLimit W x (reflectSite i x)| ≤
          C * pin ν i x * (Real.sqrt ((latticeRadius z : ℝ) / s) + ∑ w ∈ W, pin ν i w) := by
  obtain ⟨K, hK, hratio⟩ := exists_axial_factor ν
  let C := Real.sqrt (80 * K) + 4 * K
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro s hs i x hx z hz W hW
  let y := x - reflectSite i z
  have hi := coordinate_le z i
  have hy : y i = x i - -(z i) := by simp [y, reflectSite_apply]
  have he : reflectSite i y = reflectSite i x - z := by
    unfold y
    rw [Lattice.reflectSite_sub, Lattice.reflectSite_invol]
  have hm := Grid.survivalLimit_move_of_shell ν h i (W := W) (x := x) (y := y) (z := x)
    (fun w hw => by have := hW w hw; omega) (by omega) (by omega) (by omega)
  rw [← he]
  refine hm.trans ?_
  let P := pin ν i x
  let R := (latticeRadius z : ℝ) / s
  let Q := ∑ w ∈ W, pin ν i w
  have hP : 0 < P := pin_pos ν i x
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun w _ => (pin_pos ν i w).le
  have hR : 0 ≤ R := by unfold R; positivity
  have hax : axialCorrelation ν (x i).natAbs ≤ K * P := by
    unfold P
    rw [pin_eq_axial]
    exact hratio _ _ (by omega) (by omega)
  have hsqrt : Real.sqrt (P * (pin ν i y + P - 2 * spinCorrelation ν (reflectSite i x - y))) ≤
      C * P * Real.sqrt R := by
    have hC : Real.sqrt (80 * K) ≤ C := le_add_of_nonneg_right (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hP.le)
      (Real.sqrt_nonneg R))
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hR]
    calc
      _ ≤ P * (80 * R * axialCorrelation ν (x i).natAbs) :=
        mul_le_mul_of_nonneg_left (difference_le ν hs i x hx z hz) hP.le
      _ ≤ P * (80 * R * (K * P)) := by gcongr
      _ = _ := by ring
  have hcross : spinCorrelation ν (reflectSite i y - x) ≤ axialCorrelation ν (x i).natAbs := by
    refine (ν.spinCorrelation_le_axial _ i).trans (ν.axial_antitone ?_)
    simp only [Pi.sub_apply, reflectSite_apply, Function.update_self]
    omega
  have hpin : P ≤ axialCorrelation ν (x i).natAbs := by
    unfold P
    rw [pin_eq_axial]
    exact ν.axial_antitone (by omega)
  have hsum : (spinCorrelation ν (reflectSite i y - x) + P) * (2 * Q) ≤ C * P * Q := by
    have hC : 4 * K ≤ C := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    calc
      _ ≤ (K * P + K * P) * (2 * Q) := mul_le_mul_of_nonneg_right
        (add_le_add (hcross.trans hax) (hpin.trans hax)) (by positivity)
      _ = 4 * K * P * Q := by ring
      _ ≤ _ := by gcongr
  rw [mul_add]
  exact add_le_add hsqrt hsum

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid

/-- The same comparison for local observables of the source component. -/
theorem abs_sourceLimit_sub_le_of_shell (ν : CriticalState) (h : VanishingShell ν)
    (x b : Site) {F G H : Obs} (hF : LocalObs F) (hG : LocalObs G) (hH : LocalObs H)
    (hcomp : ∀ K, |F K - G K| ≤ H K) :
    |sourceLimit x b F - sourceLimit x b G| ≤ sourceLimit x b H := by
  rw [abs_sub_le_iff, ← sourceLimit_sub_of_shell ν h x b hF hG, ← sourceLimit_sub_of_shell ν h x b hG hF]
  exact ⟨sourceLimit_mono_of_shell ν h x b (hF.sub hG) hH fun K => (abs_sub_le_iff.mp (hcomp K)).1,
    sourceLimit_mono_of_shell ν h x b (hG.sub hF) hH fun K => (abs_sub_le_iff.mp (hcomp K)).2⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid

/-- Bring a displaced source label back to the anchor by translating both
the far endpoint and the center of every shell. -/
theorem block_long_translate_of_shell (ν : CriticalState) (h : VanishingShell ν)
    (x b z : Site) (r : ℕ → ℕ) (j : ℕ) :
    (block ν x r j).long (x + z) b = (block ν (x - z) r j).long x (b - z) := by
  simpa only [Mark.long, sub_add_cancel, block_keep_translate] using
    (sourceLimit_translate_of_shell ν h x (b - z) z (block ν x r j).localObs_keep).symm

private def visitCost (ν : CriticalState) (x z : Site) (r : ℕ) (m : Mark) : Obs :=
  fun K => shiftCost ν z r * ∑ w ∈ translate x (box (4 * r)), m.keep K * visits w K

private theorem visitCost_local (ν : CriticalState) (x z : Site) (r : ℕ) (m : Mark) :
    LocalObs (visitCost ν x z r m) :=
  (LocalObs.sum _ (fun w K => m.keep K * visits w K) fun w _ =>
    m.localObs_keep.mul (LocalObs.visits w)).const_mul _

private theorem abs_keep_sub_le_visitCost (ν : CriticalState) (x z : Site) (r : ℕ → ℕ) (j : ℕ)
    (hr : ∀ l < j, 0 < r l) (hz : ∀ l < j, latticeRadius z ≤ r l) (K : Finset Site) :
    |(block ν (x - z) r j).keep K - (block ν x r j).keep K| ≤
      ∑ l ∈ Finset.range j, visitCost ν x z (r l) (block ν x r l) K := by
  induction j with
  | zero => rw [block_keep_zero, block_keep_zero]; simp
  | succ j ih =>
    rw [block_keep_succ, block_keep_succ, Finset.sum_range_succ]
    refine (abs_sub_le _ ((block ν x r j).keep K * (step ν (x - z) (r j)).keep K) _).trans
      (add_le_add ?_ ?_)
    · rw [← sub_mul, abs_mul, abs_of_nonneg (Mark.keep_nonneg _ _)]
      refine (mul_le_of_le_one_right (abs_nonneg _) (Mark.keep_le_one _ _)).trans ?_
      exact ih (fun l hl => hr l (Nat.lt_succ_of_lt hl)) (fun l hl => hz l (Nat.lt_succ_of_lt hl))
    · rw [← mul_sub, abs_mul, abs_of_nonneg (Mark.keep_nonneg _ _)]
      have hc := (abs_step_keep_sub_le ν (x - z) x (r j) K).trans
        (abs_count_sub_le_visits ν x z (r j) (hr j j.lt_succ_self) (hz j j.lt_succ_self) K)
      refine (mul_le_mul_of_nonneg_left hc (Mark.keep_nonneg _ _)).trans_eq ?_
      rw [visitCost, ← Finset.mul_sum, mul_left_comm]

private theorem sourceLimit_visitCost (ν : CriticalState) (h : VanishingShell ν)
    (x b z : Site) (r : ℕ) (m : Mark) :
    sourceLimit x b (visitCost ν x z r m) =
      shiftCost ν z r * ∑ w ∈ translate x (box (4 * r)), m.first x b w := by
  let S := translate x (box (4 * r))
  let F (w : Site) (K : Finset Site) := m.keep K * visits w K
  have hF (w : Site) (_ : w ∈ S) : LocalObs (F w) := m.localObs_keep.mul (LocalObs.visits _)
  unfold visitCost
  rw [sourceLimit_const_mul_of_shell ν h x b _ (LocalObs.sum S F hF),
    sourceLimit_sum_of_shell ν h x b S F hF]
  rfl

/-- A shift of the block at fixed endpoints costs at most a sum of
one-site visits in the original prefix experiments. -/
theorem block_long_shift_le_visits_of_shell (ν : CriticalState) (h : VanishingShell ν)
    (x b z : Site) (r : ℕ → ℕ) (j : ℕ) (hr : ∀ l < j, 0 < r l)
    (hz : ∀ l < j, latticeRadius z ≤ r l) :
    |(block ν (x - z) r j).long x b - (block ν x r j).long x b| ≤
      ∑ l ∈ Finset.range j, shiftCost ν z (r l) *
        ∑ w ∈ translate x (box (4 * r l)), (block ν x r l).first x b w := by
  let F (l : ℕ) := visitCost ν x z (r l) (block ν x r l)
  have hF (l : ℕ) (_ : l ∈ Finset.range j) : LocalObs (F l) := visitCost_local _ _ _ _ _
  refine (abs_sourceLimit_sub_le_of_shell ν h x b (block ν (x - z) r j).localObs_keep
    (block ν x r j).localObs_keep (LocalObs.sum (Finset.range j) F hF)
    (abs_keep_sub_le_visitCost ν x z r j hr hz)).trans_eq ?_
  rw [sourceLimit_sum_of_shell ν h x b _ F hF]
  exact Finset.sum_congr rfl fun l _ => sourceLimit_visitCost ν h x b z (r l) _

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid

/-- Flatness controls the first visits through the mass of the fourfold box. -/
private theorem first_sum_le (ν : CriticalState) (h : VanishingShell ν)
    (m : Mark) (x b : Site) (r : ℕ) (hf : m.Flat x b r) :
    (∑ w ∈ translate x (box (4 * r)), m.first x b w) ≤
      2 * m.long x b * ∑ w ∈ translate x (box (4 * r)), spinCorrelation ν (w - x) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => (m.first_le_of_shell ν h x b w).trans ?_
  have hw' := mem_box_iff_latticeRadius_le.mp (mem_translate.mp hw)
  rw [mul_comm (2 * m.long x b)]
  exact mul_le_mul_of_nonneg_left (hf.bounds hw').2 (ν.spinCorrelation_nonneg _)

private theorem exists_block_shift_bound (ν : CriticalState) (h : VanishingShell ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x b z : Site) (r : ℕ → ℕ) (j : ℕ),
      (∀ l < j, 0 < r l) → (∀ l < j, (block ν x r l).Flat x b (r l)) →
      (∀ l < j, latticeRadius z ≤ r l) →
      |(block ν (x - z) r j).long x b - (block ν x r j).long x b| ≤
        C * ∑ l ∈ Finset.range j, (block ν x r l).long x b * ((latticeRadius z : ℝ) / r l) := by
  obtain ⟨C, hC, hmass⟩ := exists_four_box_mass_le ν
  refine ⟨6 * C, by positivity, ?_⟩
  intro x b z r j hr hf hz
  refine (block_long_shift_le_visits_of_shell ν h x b z r j hr hz).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hlt := Finset.mem_range.mp hl
  let m := block ν x r l
  have hm := m.long_nonneg_of_shell ν h x b
  have hvis := (first_sum_le ν h m x b (r l) (hf l hlt)).trans
    (mul_le_mul_of_nonneg_left (hmass x (r l) (hr l hlt)) (by positivity))
  refine (mul_le_mul_of_nonneg_left hvis (shiftCost_nonneg ν z (r l))).trans_eq ?_
  have hχ := ν.boxSusceptibility_pos (r l)
  dsimp only [shiftCost, m]
  field_simp
  ring

/-- Average the reflection estimate for a deterministic set over the marks
of a translated block. Only the total expected pin charge enters. -/
private theorem exists_block_endpoint_bound (ν : CriticalState) (h : VanishingShell ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ (i : Fin 3) (x : Site), (s : ℤ) ≤ 4 * x i →
      ∀ (r : ℕ → ℕ) (j : ℕ), (∀ l < j, 0 < r l ∧ 128 * r l ≤ s) →
      ∀ z : Site, 128 * latticeRadius z ≤ s →
        let m := block ν (x - z) r j
        |m.long x (reflectSite i x - z) - m.long x (reflectSite i x)| ≤
          C * pin ν i x * (Real.sqrt ((latticeRadius z : ℝ) / s) +
            ∑ l ∈ Finset.range j, (r l : ℝ) / s) := by
  obtain ⟨A, hA, hmove⟩ := exists_survivalLimit_move_of_shell ν h
  obtain ⟨B, hB, hbudget⟩ := exists_block_budget ν
  refine ⟨A * (1 + B), by positivity, ?_⟩
  intro s hs i x hx r j hr z hz m
  obtain ⟨hside, hcost⟩ := hbudget s hs i x hx r j hr z hz
  let R := Real.sqrt ((latticeRadius z : ℝ) / s)
  let T := ∑ l ∈ Finset.range j, (r l : ℝ) / s
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
  have hp := pin_pos ν i x
  rw [m.long_eq_of_shell ν h, m.long_eq_of_shell ν h]
  refine (m.abs_avg_sub_le (H := fun W => A * pin ν i x * (R + ∑ w ∈ W, pin ν i w))
    (fun W hw => hmove s hs i x hx z (by omega) W fun w hW => hside w (hw hW))).trans ?_
  rw [m.avg_const_mul, m.avg_add, m.avg_const]
  change A * pin ν i x * (R + m.charge (pin ν i)) ≤ A * (1 + B) * pin ν i x * (R + T)
  calc
    _ ≤ A * pin ν i x * ((1 + B) * (R + T)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change m.charge (pin ν i) ≤ B * T at hcost
      linarith only [hcost, hT, mul_nonneg hB.le hR]
    _ = _ := by ring

/-- Uniform transport estimate for an arbitrary sequence of shell radii.
Only the preceding shells have to satisfy flatness at their own scales. -/
theorem exists_transport_of_shell (ν : CriticalState) (h : VanishingShell ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ (i : Fin 3) (x : Site), (s : ℤ) ≤ 4 * x i →
      ∀ (r : ℕ → ℕ) (j : ℕ), (∀ l < j, 0 < r l ∧ 128 * r l ≤ s) →
      (∀ l < j, (block ν x r l).Flat x (reflectSite i x) (r l)) →
      ∀ z : Site, 128 * latticeRadius z ≤ s → (∀ l < j, latticeRadius z ≤ r l) →
        let b := reflectSite i x
        let p := fun l => (block ν x r l).long x b
        |(block ν x r j).long (x + z) b - p j| ≤
          C * pin ν i x * (Real.sqrt ((latticeRadius z : ℝ) / s) +
            ∑ l ∈ Finset.range j, (r l : ℝ) / s) +
          C * ∑ l ∈ Finset.range j, p l * ((latticeRadius z : ℝ) / r l) := by
  obtain ⟨A, hA, hfar⟩ := exists_block_endpoint_bound ν h
  obtain ⟨B, hB, hnear⟩ := exists_block_shift_bound ν h
  refine ⟨A + B, by positivity, ?_⟩
  intro s hs i x hx r j hr hf z hz hz' b p
  rw [block_long_translate_of_shell ν h]
  refine (abs_sub_le _ ((block ν (x - z) r j).long x b) _).trans
    (add_le_add ((hfar s hs i x hx r j hr z hz).trans ?_)
      ((hnear x b z r j (fun l hl => (hr l hl).1) hf hz').trans ?_))
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (pin_pos ν i x).le)
      (add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity))
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le)
      (Finset.sum_nonneg fun l _ => mul_nonneg ((block ν x r l).long_nonneg_of_shell ν h x b) (by positivity))

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

end
