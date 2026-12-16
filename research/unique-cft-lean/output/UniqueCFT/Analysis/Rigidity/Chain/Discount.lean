module

public import UniqueCFT.Analysis.Rigidity.Chain.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Loss of radius absorbs growth both of the edge and of its
modulus. A square-root dilation estimate leaves a fixed fraction
of the step as a strict decrease. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Set

def RootGrowth (σ : ℝ → ℝ) : Prop :=
  ∀ k : ℝ, 1 ≤ k → ∀ t : ℝ, σ (k*t) ≤ Real.sqrt k * σ t

variable {E : Type*} [NormedAddCommGroup E] {v : E → ℝ} {σ : ℝ → ℝ} {n : ℕ}
    {p q : ℕ → E} {h C : ℝ} {S : Set E} {L : Length E}

theorem fine_eighth (hc : 0 ≤ C) (n : ℕ) (p : ℕ → E) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/8 ∧ Fine C h n p := by
  obtain ⟨t,ht,_,hf⟩ := fine_step C n p
  refine ⟨min t (1/8),lt_min ht (by norm_num),min_le_right _ _,?_⟩
  intro i hi hne
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hc)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans (hf i hi hne)

private theorem discount (hh : 0 ≤ h) :
    (1-h*7/16)*(1+h*9/64)*(1+h*9/32) ≤ 1-h/64 := by
  have h₁ : 0 ≤ h^2 := by positivity
  have h₂ : 0 ≤ h^3 := by positivity
  linarith only [h₁,h₂]

theorem RootGrowth.step (g : RootGrowth σ) (hσ : Modulus σ) (hh : 0 ≤ h)
    {x y : ℝ} (he : y ≤ (1+h*9/32)*x) :
    σ y ≤ (1+h*9/64)*σ x := by
  have hd : 1 ≤ 1+h*9/32 := le_add_of_nonneg_right (by positivity)
  have hu : Real.sqrt (1+h*9/32) ≤ 1+h*9/64 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by linarith only [sq_nonneg h]⟩
  exact (hσ.mono he).trans ((g _ hd x).trans (mul_le_mul_of_nonneg_right hu (hσ.nonneg _)))

theorem SizedAdvance.discount (a : SizedAdvance S v C L h n p q)
    (hh : 0 ≤ h) (hσ : Modulus σ) (g : RootGrowth σ)
    (hv : ∀ x ∈ S, 0 ≤ v x) (hp : ∀ i ≤ n, p i ∈ S)
    {i : ℕ} (hi : i < n) :
    L.cost v σ (q i) (q (i+1)) ≤ (1-h/64)*L.cost v σ (p i) (p (i+1)) := by
  obtain ⟨hx,hx',hv₁,_⟩ := a.1 i hi.le
  obtain ⟨hy,hy',hv₂,_⟩ := a.1 (i+1) hi
  have hd := a.2 i hi
  have he : ‖q i‖+‖q (i+1)‖ ≤ (1-h*7/16)*(‖p i‖+‖p (i+1)‖) := by
    rw [mul_add]
    exact add_le_add hx' hy'
  have h₁ := hv _ (hp i hi.le)
  have h₂ := hv _ (hp _ hi)
  have hu : v (q i)+v (q (i+1))+σ (L.value (q (i+1)-q i)) ≤
      (1+h*9/64)*(v (p i)+v (p (i+1))+σ (L.value (p (i+1)-p i))) := by
    rw [mul_add]
    exact add_le_add ((add_le_add hv₁ hv₂).trans
      (le_mul_of_one_le_left (add_nonneg h₁ h₂) (le_add_of_nonneg_right (by positivity))))
      (g.step hσ hh hd)
  have hn := add_nonneg (add_nonneg (hv _ hx) (hv _ hy)) (hσ.nonneg (L.value (q (i+1)-q i)))
  have hxq := add_nonneg (norm_nonneg (q i)) (norm_nonneg (q (i+1)))
  have hm := mul_le_mul he hu hn (hxq.trans he)
  refine (mul_le_mul hm hd (L.nonneg _) ((mul_nonneg hxq hn).trans hm)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Chain.discount hh)
    (L.cost_nonneg hσ h₁ h₂))
  unfold Length.cost
  ring

theorem Length.cost_upper (L : Length E) {x y : E}
    (hσ : Modulus σ) (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    L.cost v σ x y ≤ L.factor * Chain.cost v (fun t => σ (L.factor*t)) x y := by
  have hu := L.upper (y-x)
  have hh := add_le_add_right (hσ.mono hu) (v x+v y)
  have hn := add_nonneg (norm_nonneg x) (norm_nonneg y)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hh hn) hu (L.nonneg _)
    (mul_nonneg hn (add_nonneg (add_nonneg hx hy) (hσ.nonneg _)))).trans_eq
    (by unfold Chain.cost; ring)

end UniqueCFT.Rigidity.Chain
end
