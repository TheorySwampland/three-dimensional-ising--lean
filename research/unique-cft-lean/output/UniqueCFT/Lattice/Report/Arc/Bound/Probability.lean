module

public import UniqueCFT.Lattice.Report.Arc.Bound.Factor
public import UniqueCFT.Lattice.Report.Arc.Bound.Radius
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Conditioning on the same reports at two exterior words cancels
all pointwise likelihood ratios. Thus an exponential exterior
modulus persists with no dependence on how rare the report is. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Real
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [Fintype Y] {n : ℕ}
    {B : Null.Base A} (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (T : Reading B n Y)

private def law (j : ℕ) (x e : Site → Y) : Law (Resampling.Word Y (size n j)) where
  mass := probability w a q T j x e
  positive := probability_pos w a q T j x e
  total := probability_total w a q T j x e

theorem probability_gap :
    ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) x (m : ℕ), size n j ≤ m →
      ∀ e e' : Site → Y, (∀ i ∈ box m, e i = e' i) →
      (∑ z, |probability w a q T j x e z - probability w a q T j x e' z|) ≤
        C*(1+(j:ℝ))^d*w.value⁻¹^(m-size n j) := by
  obtain ⟨d,C,hC,he⟩ := fine_control w n (Resampling.score_controlled w a
    (Resampling.realPart B q))
  refine ⟨d,8*C,by positivity,?_⟩
  intro j x m hm e e' hee
  let D := C*(1+(j:ℝ))^d*w.value⁻¹^(m-size n j)
  let F := fun b z => B.residue (weight w a q T j x b z)
  have ht (z) : dist (log (F e z)) (log (F e' z)) ≤ D+D := by
    have hh : 0 < B.residue (likelihood a T j x z) := by
      rw [likelihood,map_prod]
      exact Finset.prod_pos fun _ _ => T.positive _ _
    simp only [F,weight,map_mul,Resampling.residue_mass,
      log_mul (Resampling.p_pos B w a q _ _ _).ne' hh.ne',dist_add_right]
    exact Resampling.p_log_distance B w a q ((he j x).2 m hm e e' hee) z
  have hd : dist (log (B.residue (partition w a q T j x e)))
      (log (B.residue (partition w a q T j x e'))) ≤ D+D := by
    have hh (y) := partition_pos w a q T j x y
    simp only [partition,map_sum] at hh ⊢
    exact Speed.log_dist_total (p := F e) (q := F e') (weight_pos _ _ _ _ _ _ _)
      (weight_pos _ _ _ _ _ _ _) ht (hh _) (hh _)
  refine (Resampling.law_variation (law w a q T j x e) (law w a q T j x e')
    (d := (D+D)+(D+D)) ?_).trans_eq ?_
  · intro z
    exact Speed.log_dist_div (weight_pos _ _ _ _ _ _ _ _) (weight_pos _ _ _ _ _ _ _ _)
      (partition_pos _ _ _ _ _ _ _) (partition_pos _ _ _ _ _ _ _) (ht z) hd
  unfold D
  ring

end UniqueCFT.Report.Arc.Posterior
end
