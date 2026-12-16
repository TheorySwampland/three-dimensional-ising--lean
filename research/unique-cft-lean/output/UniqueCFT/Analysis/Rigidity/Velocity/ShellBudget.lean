module

public import UniqueCFT.Analysis.Rigidity.Velocity.ShellArc
public import UniqueCFT.Analysis.Rigidity.Velocity.Bend
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A purely geometric criterion on the jumps of a path's tensions.
Only the upper bound on signed logarithmic work is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Shell

open Finset Circuit Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n m N : ℕ} {p : ℕ → E} {l : ℕ → ℝ} {K : ℝ}

def energy (p : ℕ → E) (l : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, l i*‖p (i+1)-p i‖^2

def jumps (p : ℕ → E) (l : ℕ → ℝ) (n : ℕ) (i : Fin (n+1)) : E := -bend p l i

structure Resolution (p : ℕ → E) (l : ℕ → ℝ) (N : ℕ) (K : ℝ)
    (u : Fin m → Fin (n+1) → ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ u j i
  full : ∀ i, ∑ j, u j i = 1
  size : ∀ j, Circuit.size (u j) ≤ N
  net : ∀ j, Circuit.net (jumps p l n) (u j) = 0
  cost : (∑ j, Circuit.cost (fun i => ‖p (i+1)-p i‖) n Fin.val
    (jumps p l n) (u j)) ≤ K * energy p l n

def ArcBound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∃ N : ℕ, ∃ K ≥ (0:ℝ), ∀ (p : ℕ → E) (l : ℕ → ℝ) (n : ℕ),
    (∀ i ≤ n, ‖p i‖ ≤ 1) → (∀ i, 0 ≤ l i) → l n = 0 →
      ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ), Resolution p l N K u ∧
        (∑ j, charge p (jumps p l n) (u j) (fun q => Real.log (duration p q))) ≤
          K * energy p l n

variable [FiniteDimensional ℝ E] {F : E → ℝ}

theorem current_eq (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ) (n : ℕ) :
    (fun i : Fin (n+1) => current F p l b a i) = jumps p l n := by
  funext i
  rw [current,force,jumps,bend]
  abel

theorem obstruction (N : ℕ) (hK : 0 ≤ K) (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hn : ∀ x, 0 ≤ F x) :
    ∃ r > (0:ℝ), ¬Chain.MildSpeed (closedBall (0:E) r) F 2 →
      ∃ (n : ℕ) (p : ℕ → E) (l : ℕ → ℝ), (∀ i ≤ n, ‖p i‖ ≤ 1) ∧
        (∀ i, 0 ≤ l i) ∧ l n = 0 ∧ energy p l n < 8 ∧
        ∀ {m : ℕ} {u : Fin m → Fin (n+1) → ℝ}, Resolution p l N K u →
          K * energy p l n <
            ∑ j, charge p (jumps p l n) (u j) (fun q => Real.log (duration p q)) := by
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
  let r := min R (Real.exp (-2*(8*K+1+8*K)))
  have hr : r ≤ R := min_le_left _ _
  refine ⟨r,lt_min hR (Real.exp_pos _),?_⟩
  intro hf
  obtain ⟨n,p,l,b,hp,hx,h,hcal,_⟩ := hc (closedBall_subset_closedBall hr) hf
  have ht (i : ℕ) (hi : i ≤ n) : Real.log ‖p i‖ ≤ -2*(8*K+1+8*K) :=
    (Real.log_le_iff_le_exp (norm_pos_iff.mpr (hp i hi).2)).mpr
      ((mem_closedBall_zero_iff.mp (hp i hi).1).trans (min_le_right _ _))
  have hs (i : ℕ) (hi : i ≤ n) : ‖p i‖ ≤ 1 :=
    (Real.le_exp_log _).trans (Real.exp_le_one_iff.mpr (by linarith only [ht i hi,hK]))
  have hq (i : ℕ) (hi : i ≤ n) : ‖p i-p 0‖ ≤ ‖p 0‖/2 := by
    linarith only [hx 0 (Nat.zero_le n) i hi]
  have hE := h.edge_bound hD.le
  refine ⟨n,p,l,hs,h.edge,h.stop _ le_rfl,hE,?_⟩
  intro m u hu
  have h₀ := ht 0 (Nat.zero_le _)
  have hJ := hu.net
  have hcost := hu.cost
  rw [← current_eq F p l b 0 n] at hJ hcost
  have hb := (h.escape he.le hd hK hk (by linarith only [h₀,hK]) h₀ hcal hq
    hu.nonneg hu.full hu.size hJ hcost).2
  rw [current_eq] at hb
  exact lt_trans (by unfold energy; linarith only [mul_le_mul_of_nonneg_left hE.le hK]) hb

theorem ArcBound.mild (h : ArcBound E) (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ r > (0:ℝ), Chain.MildSpeed (closedBall (0:E) r) F 2 := by
  obtain ⟨N,K,hK,h⟩ := h
  obtain ⟨r,hr,hf⟩ := obstruction N hK hF hz hn
  refine ⟨r,hr,?_⟩
  by_contra ht
  obtain ⟨n,p,l,hp,hℓ,hl,_,he⟩ := hf ht
  obtain ⟨m,u,hu,ha⟩ := h p l n hp hℓ hl
  exact (he hu).not_ge ha

end UniqueCFT.Rigidity.Velocity.Shell
end
