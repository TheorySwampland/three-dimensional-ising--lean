module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitProjectionShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A failure of the velocity estimate in every ball would force
concentrated backward currents at least logarithmic in the inverse
radius, simultaneously in all sparse resolutions of one path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Shell

open Real Finset Circuit Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {p : ℕ → E} {l b : ℕ → ℝ}
    {n m N : ℕ} {ε δ K : ℝ} {u : Fin m → Fin (n+1) → ℝ}

theorem Charge.loss (h : Charge F δ (1/8) n p l b)
    (he : 0 ≤ ε) (hd : 2*ε ≤ δ) (hk : ε*K ≤ 1/16)
    (hc : Calibrated F N ε (p 0)) (hp : ∀ i ≤ n, ‖p i-p 0‖ ≤ ‖p 0‖/2)
    (h₀ : 0 < ‖p 0‖) (ha : log ‖p 0‖ < 0)
    (hr : 2*(N+2:ℝ)*K ≤ -log ‖p 0‖) (hu : Resolution p l N K u) :
    -log ‖p 0‖ * (1+energy p l n) / 2 < packetLoss p (jumps p l n) u := by
  have hj := hu.net
  have hcost := hu.cost
  rw [←current_eq F p l b 0 n] at hj hcost
  have hh := h.negative he hd hk hc hp hu.nonneg hu.full hu.size hj hcost
  simp only [charge_div p _ _ (fun q => log ‖chord p q‖) (log ‖p 0‖),
    ← Finset.sum_div] at hh
  have ht := (div_lt_iff_of_neg ha).mp hh
  rw [current_eq] at ht
  have hdia (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j ≤ n) : ‖p j-p i‖ ≤ ‖p 0‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (p 0) _).trans ?_
    rw [norm_sub_rev (p 0)]
    linarith only [hp i hi,hp j hj]
  have hn := hu.chord_le h.edge (h.stop _ le_rfl) h₀ hdia
  have he₀ : 0 ≤ energy p l n :=
    sum_nonneg fun i _ => mul_nonneg (h.edge i) (sq_nonneg _)
  unfold projectionMass at hn
  linarith only [ht,hn,mul_le_mul_of_nonneg_right hr he₀,
    mul_le_mul_of_nonneg_left hu.cost (by positivity : (0:ℝ) ≤ N+2)]

theorem projection_obstruction (N : ℕ) (hK : 0 ≤ K) (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ R > (0:ℝ), ∀ r ∈ Set.Ioc (0:ℝ) R, ¬Chain.MildSpeed (closedBall (0:E) r) F 2 →
      ∃ (n : ℕ) (p : ℕ → E) (l : ℕ → ℝ),
        (∀ i ≤ n, p i ∈ closedBall (0:E) r ∧ p i ≠ 0) ∧
        (∀ i ≤ n, ∀ j ≤ n, ‖p j-p i‖ ≤ (1/2)*‖p i‖) ∧
        (∀ i, 0 ≤ l i) ∧ l n = 0 ∧ energy p l n < 8 ∧
        ∀ {m : ℕ} {u : Fin m → Fin (n+1) → ℝ}, Resolution p l N K u →
          -log ‖p 0‖ * (1+energy p l n) / 2 < packetLoss p (jumps p l n) u := by
  let D := tolerance (Module.finrank ℝ E)*(1/2)
  have hD : 0 < D := mul_pos (tolerance_pos _) (by norm_num)
  let ε := min (D/2) ((1/16)/(K+1))
  have he : 0 < ε := lt_min (half_pos hD) (by positivity)
  have hd : 2*ε ≤ D := by linarith only [show ε ≤ D/2 from min_le_left _ _]
  have hk : ε*K ≤ 1/16 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le).trans
      ((le_div_iff₀ (by positivity : 0 < K+1)).mp (min_le_right _ _))
  obtain ⟨R,hR,hc⟩ := charged_cluster N hF hz hn
    (by constructor <;> norm_num : (1/2:ℝ) ∈ Set.Ioc 0 (1/2)) he
  refine ⟨min R (exp (-(2*(N+2:ℝ)*K+1))),lt_min hR (exp_pos _),?_⟩
  intro r hr hf
  obtain ⟨n,p,l,b,hp,hx,h,hcal,_⟩ := hc
    (closedBall_subset_closedBall (hr.2.trans (min_le_left _ _))) hf
  have h₀ := hp 0 (Nat.zero_le _)
  have ht : log ‖p 0‖ ≤ -(2*(N+2:ℝ)*K+1) :=
    (log_le_iff_le_exp (norm_pos_iff.mpr h₀.2)).mpr
      ((mem_closedBall_zero_iff.mp h₀.1).trans (hr.2.trans (min_le_right _ _)))
  have hq (i : ℕ) (hi : i ≤ n) : ‖p i-p 0‖ ≤ ‖p 0‖/2 := by
    linarith only [hx 0 (Nat.zero_le n) i hi]
  refine ⟨n,p,l,hp,hx,h.edge,h.stop _ le_rfl,h.edge_bound hD.le,fun hu => ?_⟩
  exact h.loss he.le hd hk hcal hq (norm_pos_iff.mpr h₀.2)
    (ht.trans_lt (neg_neg_of_pos (by positivity))) (by linarith only [ht]) hu

end UniqueCFT.Rigidity.Velocity.Shell
end
