module

public import UniqueCFT.Analysis.Rigidity.Velocity.PowerGrid
public import UniqueCFT.Analysis.Rigidity.Velocity.PowerAngles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Prescribed relative logarithmic rates on bounded ranges of
separation orders. The simultaneous velocity bound is chosen after
the comparison range, the tolerance and the sample size. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Power

open Set Metric
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C T ε : ℝ} {m n : ℕ} {p V : ι → E}

theorem Ordered.grid (h : Ordered m p V) (hn : n+1 ≤ m)
    (a b : ι × ι) (ha : 0 < ‖chord p a‖) (hb : 0 < ‖chord p b‖)
    (k : ℕ) (hk : 0 < k) (hm : k ≤ m) :
    (‖chord p a‖^(n+1) ≤ ‖chord p b‖^k →
      2*k*rate (chord p b) (chord V b) ≤
        2*((n+1:ℕ):ℝ)*rate (chord p a) (chord V a) + 1) ∧
    (‖chord p b‖^k ≤ ‖chord p a‖^(n+1) →
      2*((n+1:ℕ):ℝ)*rate (chord p a) (chord V a) ≤
        2*k*rate (chord p b) (chord V b) + 1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let u : Index ι m := (a,⟨n,hn⟩)
  let v : Index ι m := (b,⟨j,hm⟩)
  constructor
  · intro h₀
    simpa only [u,v,scale,slope,Nat.cast_add,Nat.cast_one,Nat.cast_succ] using
      h u v (length_pos p u ha) (length_le p u v h₀)
  intro h₀
  simpa only [u,v,scale,slope,Nat.cast_add,Nat.cast_one,Nat.cast_succ] using
    h v u (length_pos p v hb) (length_le p v u h₀)

def Prescribed (T ε : ℝ) (p V : ι → E) : Prop :=
  ∀ a b : ι × ι, 0 < ‖chord p a‖ → 0 < ‖chord p b‖ →
    |min T (Real.log ‖chord p a‖ / Real.log ‖chord p b‖) -
      min T (rate (chord p a) (chord V a) / rate (chord p b) (chord V b))| ≤ ε

theorem prescribed_of_ordered (h : Ordered m p V) (hV : Linked F C ε p V)
    (hT : 0 ≤ T) (hn : n+1 ≤ m) (hm : ((n+1:ℕ):ℝ)*T+1 ≤ m)
    (he : 2/((n+1:ℕ):ℝ) ≤ ε) (hp : ∀ i, ‖p i‖ ≤ 1/4) : Prescribed T ε p V := by
  have hlt (a : ι × ι) : ‖chord p a‖ < 1 := by
    exact (norm_sub_le _ _).trans_lt (by linarith only [hp a.2,hp a.1])
  intro a b ha hb
  exact (log_grid ha (hlt a) hb (hlt b) (hV.bounds a).1 (hV.bounds b).1
    hT (Nat.succ_pos n) hm (h.grid hn a b ha hb)).trans he

theorem prescribed_ball [Fintype ι] [FiniteDimensional ℝ E]
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ p : ι → E, (∀ i, p i ∈ closedBall 0 r) →
      ∃ V : ι → E, Linked F C ε p V ∧ Prescribed T ε p V := by
  obtain ⟨n,hn'⟩ := exists_nat_gt (2/ε)
  have he : 2/((n+1:ℕ):ℝ) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith only [(div_lt_iff₀ hε).mp hn',hε]
  obtain ⟨m,hm⟩ := exists_nat_gt (((n+1:ℕ):ℝ)*T+1)
  obtain ⟨C,hC,r,hr,h⟩ := ordered_ball (ι := ι) (max m (n+1)) hF hz hn hε
  refine ⟨C,hC,min r (1/4),lt_min hr (by positivity),?_⟩
  intro p hp
  obtain ⟨V,hV,hs⟩ := h p (fun i => closedBall_subset_closedBall (min_le_left _ _) (hp i))
  refine ⟨V,hV,prescribed_of_ordered hs hV hT (le_max_right _ _) ?_ he ?_⟩
  · exact hm.le.trans (Nat.cast_le.mpr (le_max_left _ _))
  exact fun i => (mem_closedBall_zero_iff.mp (hp i)).trans (min_le_right _ _)

end UniqueCFT.Rigidity.Velocity.Power
end
