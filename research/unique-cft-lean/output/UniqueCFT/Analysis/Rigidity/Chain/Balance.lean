module

public import UniqueCFT.Analysis.Rigidity.Chain.Cell
public import UniqueCFT.Analysis.Rigidity.Chain.Step
import UniqueCFT.Analysis.Rigidity.Chain.Minimize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One simultaneous step rules out any positive maximum of the
excess work. The number of vertices and the step size are unrelated. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ} {σ : ℝ → ℝ} {n : ℕ} {p q : ℕ → E} {h C K : ℝ} {S : Set E} {ω : Form E}

theorem Advance.work_le (a : Advance S v C h n p q) (hh : 0 ≤ h)
    (hf : Fine C h n p) (hσ : Modulus σ) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (hv : ∀ x ∈ S, 0 ≤ v x) (hp : ∀ i ≤ n, p i ∈ S)
    (ht : Triangles S v ω K σ) (h₀ : edge ω (p 0) (q 0) = 0)
    (hn : edge ω (p n) (q n) = 0) :
    |work ω p n-work ω q n| ≤ h*C*K*charge v σ p n := by
  have he : ∑ i ∈ Finset.range n,
      (edge ω (p (i+1)) (q (i+1))-edge ω (p i) (q i)) = 0 := by
    rw [Finset.sum_range_sub (fun i => edge ω (p i) (q i)),hn,h₀,sub_zero]
  rw [work,work,← Finset.sum_sub_distrib]
  conv_lhs =>
    arg 1
    rw [← add_zero (∑ i ∈ Finset.range n, (edge ω (p i) (p (i+1))-edge ω (q i) (q (i+1)))),
      ← he,← Finset.sum_add_distrib]
  rw [charge,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ hi =>
    a.cell hh hf hσ hk hc hv hp ht (Finset.mem_range.mp hi))

private theorem improve {X Y P Q : ℝ} (hc : 0 < C) (hk : 0 < K) (hh : 0 < h) (hp : 0 < P)
    (hx : |X-Y| ≤ h*C*K*P) (hq : Q ≤ (1-h/4)*P) :
    |X|-8*C*K*P < |Y|-8*C*K*Q := by
  have hb := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 8*C*K)
  linarith only [hb,(abs_sub_abs_le_abs_sub X Y).trans hx,
    (by positivity : 0 < h*C*K*P)]

theorem Step.bound (s : Step S v C) (hc : 0 < C)
    (hs : IsCompact S) (hv : ∀ x ∈ S, 0 ≤ v x) (hv' : ContinuousOn v S)
    (hw : ContinuousOn ω S) (hz : ∀ x, v x = 0 → ω x = 0)
    (hσ : Modulus σ) (hσ' : Continuous σ) (hk : 0 < K)
    (ht : Triangles S v ω K σ) : Bound S v ω (8*C*K) σ := by
  apply Bound.of_descent hs hv' hw hσ'
  intro n p hp h₀ hn he
  have hp' (i : ℕ) (hi : i ≤ n) := hv _ (hp i hi)
  have hnonneg : 0 ≤ charge v σ p n := Finset.sum_nonneg fun i hi =>
    cost_nonneg hσ (hp' _ (Finset.mem_range.mp hi).le) (hp' _ (Finset.mem_range.mp hi))
  have hpos := charge_pos hσ hp' hz ((mul_nonneg (by positivity) hnonneg).trans_lt he)
  obtain ⟨h,hh,h₁,hf⟩ := fine_step C n p
  obtain ⟨q,hq⟩ := s n p hp h hh h₁
  have a : Advance S v C h n p q := hq
  have hx (i : ℕ) (hi : i ≤ n) (hz' : v (p i) = 0) : v (q i) = 0 :=
    ((a.1 i hi).2.2.1.trans_eq hz').antisymm (hv _ (a.1 i hi).1)
  have hl := hx 0 (Nat.zero_le _) h₀
  have hr := hx n le_rfl hn
  have hu (i : ℕ) (hp : v (p i) = 0) (hq : v (q i) = 0) :
      edge ω (p i) (q i) = 0 := by simp [edge,hz _ hp,hz _ hq]
  refine ⟨q,fun i hi => (a.1 i hi).1,hl,hr,?_⟩
  exact improve hc hk hh hpos (a.work_le hh.le hf hσ hk.le hc.le hv hp ht
    (hu _ h₀ hl) (hu _ hn hr)) (a.decrease hh.le hσ hv)

end UniqueCFT.Rigidity.Chain
end
