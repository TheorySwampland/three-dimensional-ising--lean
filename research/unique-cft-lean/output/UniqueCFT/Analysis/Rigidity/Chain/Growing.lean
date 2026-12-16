module

public import UniqueCFT.Analysis.Rigidity.Chain.Discount
public import UniqueCFT.Analysis.Rigidity.Chain.Cell
public import UniqueCFT.Analysis.Rigidity.Chain.MinimizeCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two-triangle comparison when an edge is allowed slow growth.
The time step can be chosen separately for each polygonal path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ} {σ : ℝ → ℝ} {n : ℕ} {p q : ℕ → E} {h C K : ℝ}
    {S : Set E} {ω : Form E} {L : Length E}

private theorem triangle_bound (ht : Triangles S v ω K σ) (hk : 0 ≤ K) (hσ : Modulus σ)
    (g : RootGrowth σ) {x y z : E} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    {D V R : ℝ} (hd : 0 ≤ D) (hv : 0 ≤ V) (h₁ : ‖y-x‖ ≤ 2*D)
    (h₂ : ‖z-x‖ ≤ D) (hr : ‖z-x‖ ≤ R) (hu : v x ≤ V) :
    |edge ω x y+edge ω y z+edge ω z x| ≤ K*(2*(V+σ D))*(2*D)*R := by
  have hb := hσ.nonneg D
  have hs := (g 2 one_le_two D).trans (mul_le_mul_of_nonneg_right
    (show Real.sqrt 2 ≤ 2 by rw [Real.sqrt_le_iff]; norm_num) hb)
  have he : v x+σ (2*D) ≤ 2*(V+σ D) := by linarith only [hv,hu,hs]
  have hf := mul_le_mul_of_nonneg_left he hk
  exact (ht _ hx _ hy _ hz _ h₁ (h₂.trans (by linarith only [hd]))).trans
    (mul_le_mul (mul_le_mul hf h₁ (norm_nonneg _) (by positivity)) hr (norm_nonneg _)
      (by positivity))

theorem SizedAdvance.cell (a : SizedAdvance S v C L h n p q)
    (hh : 0 ≤ h) (h₀ : h ≤ 1/8) (hf : Fine C h n p)
    (hσ : Modulus σ) (g : RootGrowth σ) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (hv : ∀ x ∈ S, 0 ≤ v x) (hp : ∀ i ≤ n, p i ∈ S)
    (ht : Triangles S v ω K σ) {i : ℕ} (hi : i < n) :
    |edge ω (p i) (p (i+1))-edge ω (q i) (q (i+1))+
      (edge ω (p (i+1)) (q (i+1))-edge ω (p i) (q i))| ≤
      4*h*C*K*L.cost v σ (p i) (p (i+1)) := by
  let D := L.value (p (i+1)-p i)
  have hd : 0 ≤ D := L.nonneg _
  have hD : ‖p (i+1)-p i‖ ≤ D := L.lower _
  have hd' : ‖q (i+1)-q i‖ ≤ 2*D := (L.lower _).trans ((a.2 i hi).trans
    (mul_le_mul_of_nonneg_right (by linarith only [h₀]) hd))
  by_cases he : p (i+1) = p i
  · have he' : q (i+1) = q i := by
      have hu : D ≤ 0 := (L.upper _).trans_eq (by rw [he,sub_self,norm_zero,mul_zero])
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (hd'.trans (by linarith only [hu])))
    have hzero : L.value 0 = 0 := le_antisymm ((L.upper _).trans_eq
      (by rw [norm_zero,mul_zero])) (L.nonneg _)
    simp [he,he',Length.cost,hzero,edge_self]
  have hf' := (hf i hi he).trans hD
  rw [mul_add] at hf'
  obtain ⟨hz,_,_,h₁⟩ := a.1 i hi.le
  obtain ⟨hw,_,hw',h₂⟩ := a.1 (i+1) hi
  have hx := hp i hi.le
  have hy := hp (i+1) hi
  have hx' := hv _ hx
  have hy' := hv _ hy
  have hv' := add_nonneg hx' hy'
  have h₃ := triangle_bound ht hk hσ g hx hy hz hd hv'
    (hD.trans (by linarith only [hd])) (h₁.trans ((le_add_of_nonneg_right
      (by positivity : 0 ≤ h*C*‖p (i+1)‖)).trans hf')) h₁ (le_add_of_nonneg_right hy')
  have h₄ := triangle_bound ht hk hσ g hw hz hy hd hv' (by rw [norm_sub_rev]; exact hd')
    (by rw [norm_sub_rev]; exact h₂.trans ((le_add_of_nonneg_left
      (by positivity : 0 ≤ h*C*‖p i‖)).trans hf')) (by rw [norm_sub_rev]; exact h₂ :
        ‖p (i+1)-q (i+1)‖ ≤ h*C*‖p (i+1)‖) (hw'.trans (le_add_of_nonneg_left hx'))
  have he' (x y z w : E) : edge ω x y-edge ω z w+(edge ω y w-edge ω x z) =
      (edge ω x y+edge ω y z+edge ω z x)+(edge ω w z+edge ω z y+edge ω y w) := by
    rw [edge_swap ω x z,edge_swap ω z w,edge_swap ω y z]
    ring
  rw [he']
  exact (abs_add_le _ _).trans ((add_le_add h₃ h₄).trans_eq (by unfold D Length.cost; ring))

theorem SizedAdvance.work_le (a : SizedAdvance S v C L h n p q)
    (hh : 0 ≤ h) (h₁ : h ≤ 1/8) (hf : Fine C h n p)
    (hσ : Modulus σ) (g : RootGrowth σ) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (hv : ∀ x ∈ S, 0 ≤ v x) (hp : ∀ i ≤ n, p i ∈ S)
    (ht : Triangles S v ω K σ) (h₀ : edge ω (p 0) (q 0) = 0)
    (hn : edge ω (p n) (q n) = 0) :
    |work ω p n-work ω q n| ≤ 4*h*C*K*expense (L.cost v σ) p n := by
  have he : ∑ i ∈ Finset.range n,
      (edge ω (p (i+1)) (q (i+1))-edge ω (p i) (q i)) = 0 := by
    rw [Finset.sum_range_sub (fun i => edge ω (p i) (q i)),hn,h₀,sub_zero]
  rw [work,work,← Finset.sum_sub_distrib]
  conv_lhs =>
    arg 1
    rw [← add_zero (∑ i ∈ Finset.range n, (edge ω (p i) (p (i+1))-edge ω (q i) (q (i+1)))),
      ← he,← Finset.sum_add_distrib]
  rw [expense,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ hi =>
    a.cell hh h₁ hf hσ g hk hc hv hp ht (Finset.mem_range.mp hi))

end UniqueCFT.Rigidity.Chain
end
