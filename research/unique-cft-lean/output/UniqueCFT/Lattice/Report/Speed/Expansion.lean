module

public import UniqueCFT.Lattice.Report.Speed.PartitionBound
public import UniqueCFT.Lattice.Report.Speed.Trial
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Ring

/-! A common bound on all first derivatives and quadratic errors of
the finite physical trials. It grows polynomially in the radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Real Speed
open ConstructiveQFT.Model.Ising3D.ScalingLimit (box_card_cast)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a) (j : ℕ)
    (x : Site → P.menu.A) (u : Space P.menu.A)

def volume (n : ℕ) (w : Weight) (j : ℕ) (C : ℝ) :=
  (input n j).card * (2*w.cost) + (box j).card * C

theorem volume_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ volume n w j C := by
  have := w.cost_pos
  unfold volume
  positivity

theorem weight_bound {C : ℝ} (h : ∀ z b, FirstOrder (D.logLetter z b) (P.region w) C)
    (z : ↥(input n j) → P.menu.A) :
    FirstOrder (D.logWeight j x z) (P.region w) (volume n w j C) := by
  let L := score w (fun _ => a) z (fun _ => a)
  let F := fun i => D.logLetter (table (a := a) n j z i) (x i)
  have hd : ∀ i u, DifferentiableAt ℝ (F i) u :=
    fun _ _ => (D.logLetter_analytic _ _ _).differentiableAt
  have hL : FirstOrder L (P.region w) ((input n j).card * (2*w.cost)) :=
    FirstOrder.linear L (by have := w.cost_pos; positivity)
      (fun u v => (score_dist w _ _ _ u v).trans_eq (mul_assoc _ _ _).symm)
  exact hL.add (FirstOrder.sum (box j) F hd (fun _ => h _ _)) (fun _ => L.differentiableAt)
    (fun u => (HasFDerivAt.fun_sum (u := box j) fun i _ => (hd i u).hasFDerivAt).differentiableAt)

theorem partition_bound {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z b, FirstOrder (D.logLetter z b) (P.region w) C) :
    FirstOrder (D.logPartition j x) (P.region w)
      (volume n w j C + 4 * (volume n w j C)^2) := by
  have : Nonempty P.menu.A := ⟨a⟩
  exact free_bound (f := D.logWeight j x) (P.region_convex w)
    (fun z v => (D.logWeight_analytic j x z v).differentiableAt)
    (volume_nonneg j hC) (D.weight_bound j x h)

theorem trial_deriv :
    fderiv ℝ (D.trial j x) u =
      fderiv ℝ (D.logPartition j (Function.update x 0 (x 0))) u -
      fderiv ℝ (D.logPartition j (Function.update x 0 a)) u :=
  ((D.logPartition_analytic j _ u).differentiableAt.hasFDerivAt.sub
    (D.logPartition_analytic j _ u).differentiableAt.hasFDerivAt).fderiv

theorem trial_bound {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z b, FirstOrder (D.logLetter z b) (P.region w) C) :
    FirstOrder (D.trial j x) (P.region w)
      (2 * (volume n w j C + 4 * (volume n w j C)^2)) := by
  have hB := volume_nonneg (n := n) (w := w) j hC
  refine FirstOrder.of_variation (P.region_convex w) (by positivity)
    (fun v => (D.trial_analytic j x v).differentiableAt) ?_ ?_
  · intro z hz
    rw [trial_deriv,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      ((D.partition_bound j _ hC h).bound z hz) ((D.partition_bound j _ hC h).bound z hz))
  · intro z hz y hy
    rw [trial_deriv,trial_deriv,mul_assoc,two_mul]
    exact (dist_sub_sub_le _ _ _ _).trans
      (add_le_add ((D.partition_bound j _ hC h).variation z hz y hy)
        ((D.partition_bound j _ hC h).variation z hz y hy))

theorem growth :
    ∃ B > (0:ℝ), ∀ j x, FirstOrder (D.trial j x) (P.region w) (B * (j+2:ℝ)^6) := by
  obtain ⟨C,hC,h⟩ := D.logLetter_bound
  have := w.cost_pos
  let L := (2*n+1:ℝ)^3 * (2*w.cost) + 2^3 * C
  have hl : 0 < L := by unfold L; positivity
  refine ⟨2*(L + 4*L^2),by positivity,?_⟩
  intro j x
  have h₁ : ((input n j).card:ℝ) ≤ (2*n+1:ℝ)^3 * (j+2:ℝ)^3 := by
    refine (box_card_cast (n*(j+2))).le.trans ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  have h₂ : ((box j).card:ℝ) ≤ 2^3 * (j+2:ℝ)^3 := by
    refine (box_card_cast j).le.trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hv : volume n w j C ≤ L * (j+2:ℝ)^3 := by
    unfold volume L
    exact (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 2*w.cost))
      (mul_le_mul_of_nonneg_right h₂ hC)).trans_eq (by ring)
  have h₃ : L * (j+2:ℝ)^3 ≤ L * (j+2:ℝ)^6 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by linarith only [Nat.cast_nonneg (α := ℝ) j] : 1 ≤ (j:ℝ)+2) (by decide : 3 ≤ 6)) hl.le
  refine (D.trial_bound j x hC h).mono ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (hv.trans h₃)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (volume_nonneg j hC) hv 2)
      (by norm_num : (0:ℝ) ≤ 4))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end UniqueCFT.Report.Radial.Step
end
