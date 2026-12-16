module

public import UniqueCFT.Analysis.Rigidity.Chain.Charge
public import UniqueCFT.Analysis.Rigidity.Chain.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite path permits one common positive step smaller than
every nonzero side. Contracting adjacent distances and vertex norms
decreases its whole charge by a definite fraction of that step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] {v : E → ℝ} {σ : ℝ → ℝ} {n : ℕ}
    {p q : ℕ → E} {h C : ℝ} {S : Set E}

def Advance (S : Set E) (v : E → ℝ) (C h : ℝ) (n : ℕ) (p q : ℕ → E) : Prop :=
  (∀ i ≤ n, q i ∈ S ∧ ‖q i‖ ≤ (1-h/4)*‖p i‖ ∧ v (q i) ≤ v (p i) ∧
    ‖q i-p i‖ ≤ h*C*‖p i‖) ∧
  ∀ i < n, ‖q (i+1)-q i‖ ≤ (1-h/4)*‖p (i+1)-p i‖

def Fine (C h : ℝ) (n : ℕ) (p : ℕ → E) : Prop :=
  ∀ i < n, p (i+1) ≠ p i → h*C*(‖p i‖+‖p (i+1)‖) ≤ ‖p (i+1)-p i‖

theorem fine_step (C : ℝ) (n : ℕ) (p : ℕ → E) : ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ Fine C h n p := by
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ Finset.range n, p (i+1) ≠ p i →
      t*C*(‖p i‖+‖p (i+1)‖) ≤ ‖p (i+1)-p i‖ := by
    apply (eventually_all_finset _).mpr
    intro i hi
    by_cases he : p (i+1) = p i
    · exact Eventually.of_forall fun _ h => (h he).elim
    have hc : Continuous (fun t => t*C*(‖p i‖+‖p (i+1)‖)) :=
      (continuous_id'.mul continuous_const).mul continuous_const
    have hp : (0:ℝ)*C*(‖p i‖+‖p (i+1)‖) < ‖p (i+1)-p i‖ := by
      rw [zero_mul,zero_mul]
      exact norm_sub_pos_iff.mpr he
    exact ((hc.tendsto _).eventually (gt_mem_nhds hp)).mono fun _ h _ => h.le
  obtain ⟨h,⟨hs,ht⟩,hp⟩ := (((hh.and (gt_mem_nhds zero_lt_one)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  exact ⟨h,hp,ht.le,fun i hi => hs i (Finset.mem_range.mpr hi)⟩

theorem cost_nonneg {x y : E} (hσ : Modulus σ) (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    0 ≤ cost v σ x y :=
  mul_nonneg (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (add_nonneg (add_nonneg hx hy) (hσ.nonneg _))) (norm_nonneg _)

theorem Advance.shorter (a : Advance S v C h n p q) (hh : 0 ≤ h)
    {i : ℕ} (hi : i < n) : ‖q (i+1)-q i‖ ≤ ‖p (i+1)-p i‖ :=
  (a.2 i hi).trans (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (by positivity)))

theorem Advance.decrease (a : Advance S v C h n p q) (hh : 0 ≤ h) (hσ : Modulus σ)
    (hv : ∀ x ∈ S, 0 ≤ v x) :
    charge v σ q n ≤ (1-h/4)*charge v σ p n := by
  rw [charge,charge,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h₀ := Finset.mem_range.mp hi
  obtain ⟨hx,hx',hv₁,_⟩ := a.1 i h₀.le
  obtain ⟨hy,hy',hv₂,_⟩ := a.1 (i+1) h₀
  have hd := a.shorter hh h₀
  have he : ‖q i‖+‖q (i+1)‖ ≤ (1-h/4)*(‖p i‖+‖p (i+1)‖) := by
    rw [mul_add]
    exact add_le_add hx' hy'
  have hf := add_le_add (add_le_add hv₁ hv₂) (hσ.mono hd)
  have hn := add_nonneg (add_nonneg (hv _ hx) (hv _ hy)) (hσ.nonneg ‖q (i+1)-q i‖)
  have hm := mul_le_mul he hf hn ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans he)
  have hp := mul_nonneg (add_nonneg (norm_nonneg (q i)) (norm_nonneg (q (i+1)))) hn
  exact (mul_le_mul hm hd (norm_nonneg _) (hp.trans hm)).trans_eq (by unfold cost; ring)

variable [NormedSpace ℝ E] {ω : Form E}

theorem charge_pos (hσ : Modulus σ) (hp : ∀ i ≤ n, 0 ≤ v (p i))
    (hz : ∀ x, v x = 0 → ω x = 0) (hw : 0 < |work ω p n|) :
    0 < charge v σ p n := by
  have he : ∃ i ∈ Finset.range n, edge ω (p i) (p (i+1)) ≠ 0 := by
    by_contra! he
    exact (abs_pos.mp hw) (Finset.sum_eq_zero he)
  obtain ⟨i,hi,hne⟩ := he
  refine Finset.sum_pos' (fun j hj => cost_nonneg hσ (hp j (Finset.mem_range.mp hj).le)
    (hp _ (Finset.mem_range.mp hj))) ⟨i,hi,?_⟩
  have hxy : p (i+1) ≠ p i := by
    intro h
    exact hne (by rw [h,edge_self])
  have hd := norm_sub_pos_iff.mpr hxy
  have he : 0 < ‖p i‖+‖p (i+1)‖ := by
    rw [add_comm]
    exact hd.trans_le (norm_sub_le _ _)
  have h₁ := hp i (Finset.mem_range.mp hi).le
  have h₂ := hp _ (Finset.mem_range.mp hi)
  have hu : 0 < v (p i)+v (p (i+1)) := by
    by_contra! h
    exact hne (by rw [edge,hz _ (by linarith only [h,h₁,h₂] : v (p i) = 0),
      hz _ (by linarith only [h,h₁,h₂] : v (p (i+1)) = 0)]; simp)
  exact mul_pos (mul_pos he (add_pos_of_pos_of_nonneg hu (hσ.nonneg _))) hd

end UniqueCFT.Rigidity.Chain
end
