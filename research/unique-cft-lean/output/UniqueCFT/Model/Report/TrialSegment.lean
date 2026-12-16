module

public import UniqueCFT.Lattice.Report.Speed.Expansion
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Ring

/-! The finite-trial bound on an arbitrary compact convex set, in
particular a single line segment in the ambient norm. The constants
depend on the segment but the polynomial degree is independent of it. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Real Speed
open ConstructiveQFT.Model.Ising3D.ScalingLimit (box_card_cast)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a) (j : ℕ)
    (x : Site → P.menu.A)

set_option synthInstance.maxHeartbeats 100000

variable {K : Set (Space P.menu.A)}

private theorem weight_on {C : ℝ} (h : ∀ z b, FirstOrder (D.logLetter z b) K C)
    (z : ↥(input n j) → P.menu.A) :
    FirstOrder (D.logWeight j x z) K (volume n w j C) := by
  let L := score w (fun _ => a) z (fun _ => a)
  let F := fun i => D.logLetter (table (a := a) n j z i) (x i)
  have hd : ∀ i u, DifferentiableAt ℝ (F i) u :=
    fun _ _ => (D.logLetter_analytic _ _ _).differentiableAt
  have hL : FirstOrder L K ((input n j).card * (2*w.cost)) :=
    FirstOrder.linear L (by have := w.cost_pos; positivity)
      (fun u v => (score_dist w _ _ _ u v).trans_eq (mul_assoc _ _ _).symm)
  exact hL.add (FirstOrder.sum (box j) F hd (fun _ => h _ _)) (fun _ => L.differentiableAt)
    (fun u => (HasFDerivAt.fun_sum (u := box j) fun i _ => (hd i u).hasFDerivAt).differentiableAt)

private theorem partition_on (hk : Convex ℝ K) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z b, FirstOrder (D.logLetter z b) K C) :
    FirstOrder (D.logPartition j x) K
      (volume n w j C + 4 * (volume n w j C)^2) := by
  have : Nonempty P.menu.A := ⟨a⟩
  exact free_bound (f := D.logWeight j x) hk
    (fun z v => (D.logWeight_analytic j x z v).differentiableAt)
    (volume_nonneg j hC) (D.weight_on j x h)

private theorem trial_on (hk : Convex ℝ K) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z b, FirstOrder (D.logLetter z b) K C) :
    FirstOrder (D.trial j x) K
      (2 * (volume n w j C + 4 * (volume n w j C)^2)) := by
  have hB := volume_nonneg (n := n) (w := w) j hC
  refine FirstOrder.of_variation hk (by positivity)
    (fun v => (D.trial_analytic j x v).differentiableAt) ?_ ?_
  · intro z hz
    rw [trial_deriv,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      ((D.partition_on j _ hk hC h).bound z hz) ((D.partition_on j _ hk hC h).bound z hz))
  · intro z hz y hy
    rw [trial_deriv,trial_deriv,mul_assoc,two_mul]
    exact (dist_sub_sub_le _ _ _ _).trans
      (add_le_add ((D.partition_on j _ hk hC h).variation z hz y hy)
        ((D.partition_on j _ hk hC h).variation z hz y hy))

theorem growth_on (hK : IsCompact K) (hk : Convex ℝ K) :
    ∃ B > (0:ℝ), ∀ j x, FirstOrder (D.trial j x) K (B * (j+2:ℝ)^6) := by
  obtain ⟨C,hC,h'⟩ := FirstOrder.finite
    (fun i : Response.Block.Table n P.menu.A × P.menu.A => D.logLetter i.1 i.2)
    (fun i => D.logLetter_analytic _ _) hK hk
  have h (z b) := h' (z,b)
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
  refine (D.trial_on j x hk hC h).mono ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (hv.trans h₃)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (volume_nonneg j hC) hv 2)
      (by norm_num : (0:ℝ) ≤ 4))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end UniqueCFT.Report.Radial.Step
end

