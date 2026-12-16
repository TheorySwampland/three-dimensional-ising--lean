module

public import UniqueCFT.Lattice.Report.Null.Resampling.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The variation of the physical conditional probability in total
variation norm is bounded by four times the largest change of log
weight. The estimate is independent of the number of table entries. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial Real
open scoped Classical TensorProduct

private theorem sub_log_bound {x y d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he : dist (log x) (log y) ≤ d) : x-y ≤ d*x := by
  have ht := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at ht
  rw [Real.dist_eq,abs_le] at he
  have hh := (le_div_iff₀ hx).mp (show 1-d ≤ y/x by linarith only [he.2,ht])
  linarith only [hh]

theorem law_variation {ι : Type} [Fintype ι] (p q : Law ι) {d : ℝ}
    (he : ∀ i, dist (log (p.mass i)) (log (q.mass i)) ≤ d) :
    (∑ i, |p.mass i - q.mass i|) ≤ 2*d := by
  calc
    _ ≤ ∑ i, d * (p.mass i + q.mass i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hd := dist_nonneg.trans (he i)
      rw [abs_sub_le_iff]
      exact ⟨(sub_log_bound (p.positive i) (q.positive i) (he i)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (q.positive i).le) hd),
        (sub_log_bound (q.positive i) (p.positive i) ((dist_comm _ _).trans_le (he i))).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (p.positive i).le) hd)⟩
    _ = 2*d := by rw [←Finset.mul_sum,Finset.sum_add_distrib,p.total,q.total]; ring

variable {Y : Type} [Fintype Y] {A : Type} [CommRing A] [Algebra ℝ A]
    (B : Base A) (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)

theorem p_log_distance {k : ℕ} {x y : Site → Y} {D : ℝ}
    (he : ∀ z : Word Y k, |score w x z (fun _ => a) (realPart B q) -
      score w y z (fun _ => a) (realPart B q)| ≤ D) (z : Word Y k) :
    dist (log (p B w a q k x z)) (log (p B w a q k y z)) ≤ D+D := by
  let b : Word Y k := fun _ => a
  let u := realPart B q
  let F := fun e z => exp (score w e z b u)
  have ht (z) : dist (log (F x z)) (log (F y z)) ≤ D := by
    simp only [F,log_exp,Real.dist_eq]
    exact he z
  have hd : dist (log (total w x b u)) (log (total w y b u)) ≤ D :=
    Speed.log_dist_total (p := F x) (q := F y) (fun _ => exp_pos _)
      (fun _ => exp_pos _) ht (total_pos _ _ _ _) (total_pos _ _ _ _)
  exact Speed.log_dist_div (exp_pos _) (exp_pos _) (total_pos _ _ _ _) (total_pos _ _ _ _)
    (ht z) hd

theorem p_variation :
    ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k h : ℕ, k ≤ h → ∀ x y : Site → Y,
      (∀ i ∈ box h, x i = y i) →
      (∑ z : Word Y k, |p B w a q k x z - p B w a q k y z|) ≤
        C*(1+(k:ℝ))^d*w.value⁻¹^(h-k) := by
  obtain ⟨d,C,hC,he⟩ := score_controlled w a (realPart B q)
  refine ⟨d,4*C,by positivity,?_⟩
  intro k h hk x y hs
  let b : Word Y k := fun _ => a
  let u := realPart B q
  refine (law_variation (finite w x b u) (finite w y b u)
    (p_log_distance B w a q ((he k).2 h hk x y hs))).trans_eq ?_
  ring

end UniqueCFT.Report.Null.Resampling
end
