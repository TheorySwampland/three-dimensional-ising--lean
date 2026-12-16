module

public import UniqueCFT.Analysis.Rigidity.Profile.Short.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At the scale chosen for the approaching marks, the full stencil
has comparable separation. The loss in its derivative bound is paid
by choosing the order after the growth exponent is fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Short

open Set Filter
open scoped Topology ContDiff

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : ι} {x : Config ι} {s : Vector} {y : Config (Option ι)}
    {b d M k p Q : ℕ} {r a D T H : ℝ}

theorem stencil_range (hp : 4*(p+1:ℝ) ≤ T) (hH : 0 < H)
    (h₁ : T ≤ H*‖s‖) (h₂ : H*‖s‖ ≤ a*T) (hs : 2*‖s‖ ≤ r)
    (hy : dist y (insertAt i x s) ≤ ((p:ℝ)+1)*H⁻¹) :
    dist (drop y) x ≤ r ∧ radius i y ≤ r ∧ T/2 ≤ H*radius i y ∧ H*radius i y ≤ 2*a*T := by
  have hm : ((p:ℝ)+1)*H⁻¹ ≤ ‖s‖/4 := by
    rw [←div_eq_mul_inv,div_le_iff₀' hH]
    linarith only [hp,h₁]
  obtain ⟨hu,hv⟩ := near_insert (hy.trans hm)
  have hl : ‖s‖/2 ≤ radius i y := by linarith only [(abs_le.mp hv).1]
  have hh : radius i y ≤ 2*‖s‖ := by linarith only [(abs_le.mp hv).2,norm_nonneg s]
  exact ⟨by linarith only [hu,hs,norm_nonneg s],hh.trans hs,
    by linarith only [h₁,mul_le_mul_of_nonneg_left hl hH.le],
    by linarith only [h₂,mul_le_mul_of_nonneg_left hh hH.le]⟩

theorem cost_eq (hp : p = (d+1)*Q+d*M) (hT : 0 < T) (h : H = T^(d+1)) :
    H⁻¹^p * (D*H^Q/(T/2/H)^p) = D*2^p/T^(d*M) := by
  have hH : 0 < H := by rw [h]; positivity
  have he : T^p = H^Q*T^(d*M) := by rw [hp,pow_add,pow_mul,h]
  rw [inv_pow,div_pow,div_pow,he]
  field_simp

/-- The residual at the scale used for the fusion. -/
def Samples (b d M : ℕ) (S : Set (Config ι)) (i : ι) (F : Config (Option ι) → V) : Prop :=
  ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ᶠ k : ℕ in atTop,
    ∀ (x : Config ι), x ∈ S → ∀ z : Grid (Option ι × Fin 3),
    let y := site b (level d k) z
    let T := (b:ℝ)^k
    let H := (b:ℝ)^level d k
    dist (drop y) x ≤ r → T/2 ≤ H*radius i y → H*radius i y ≤ 2*(b:ℝ)^d*T →
      ‖F y‖ ≤ K/T^(d*M)

variable [DecidableEq ι]

/-- The derivative estimate allows any fixed loss in mesh size, with
the same exponent for all derivative orders. -/
def Bounds (b : ℕ) (S : Set (Config ι)) (i : ι) (F : Config (Option ι) → V) : Prop :=
  ∃ Q : ℕ, ∀ p : ℕ, ∃ r D : ℝ, 0 < r ∧ 0 ≤ D ∧
    ∀ n (x : Config ι), x ∈ S → ∀ y : Config (Option ι),
    dist (drop y) x ≤ r → radius i y ≤ r → 1 ≤ (b:ℝ)^n*radius i y →
      ContDiffAt ℝ ∞ F y ∧ ∀ j,
        ‖iteratedDeriv p (fun t : ℝ => F (y+t • Pi.single j 1)) 0‖ ≤
          D*((b:ℝ)^n)^Q/(radius i y)^p

end UniqueCFT.Rigidity.Profile.Short
end
