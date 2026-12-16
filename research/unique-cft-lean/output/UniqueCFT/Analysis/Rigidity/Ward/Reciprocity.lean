module

public import UniqueCFT.Analysis.Rigidity.Ward.Equation
public import UniqueCFT.Analysis.Rigidity.Ward.FlowPower
public import UniqueCFT.Analysis.Rigidity.Ward.Generator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! Evaluate the two-point Ward equation on a velocity vanishing at
both marked points. Its two local scale factors are opposite, giving
the full bilinear symmetry on the generator and hence on the step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config place)

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : E →L[ℝ] E} {K : Kernel (Fin 2) E V} {p : Position}

def pairAt (p : Position) : Config (Fin 2) := fun i => if i.1 = 0 then 0 else p i.2

@[simp] theorem pair_left (p : Position) : place (pairAt p) 0 = 0 := rfl
@[simp] theorem pair_right (p : Position) : place (pairAt p) 1 = p := rfl

theorem pair_separated (hp : p ⬝ᵥ p = 1) : pairAt p ∈ (Profile.separation (Fin 2)).region := by
  have hn : p ≠ 0 := by intro h; simp [h] at hp
  change 0 < Profile.least (pairAt p)
  obtain ⟨i,j,hij,he⟩ := Profile.least_eq (pairAt p)
  rw [he]
  fin_cases i <;> fin_cases j <;> simp_all [norm_pos_iff]

theorem pair_motion (hp : p ⬝ᵥ p = 1) : (Velocity.balance p).motion (pairAt p) = 0 := by
  funext k
  rcases k with ⟨i,j⟩
  have he : (Velocity.balance p).field (place (pairAt p) i) = 0 := by
    fin_cases i
    · exact Velocity.field_zero _
    exact Velocity.balance_fixed hp
  exact congrFun he j

theorem pair_balance (hp : p ⬝ᵥ p = 1) (h : Holds (Velocity.balance p) D K (pairAt p))
    (u v : E) : K (pairAt p) ![D u,v] = K (pairAt p) ![u,D v] := by
  have he := h.zero (pair_motion hp) ![u,v]
  have hl : slot D ![u,v] 0 = ![D u,v] := by
    funext i
    fin_cases i <;> simp [slot]
  have hr : slot D ![u,v] 1 = ![u,D v] := by
    funext i
    fin_cases i <;> simp [slot]
  rw [drive,Fin.sum_univ_two,pair_left,pair_right,Velocity.balance_origin,
    Velocity.balance_scale hp,one_smul,neg_one_smul,hl,hr,← sub_eq_add_neg] at he
  exact add_right_cancel (show K (pairAt p) ![D u,v] + -((3:ℝ) • K (pairAt p) ![u,v]) =
    K (pairAt p) ![u,D v] + -((3:ℝ) • K (pairAt p) ![u,v]) by
      simpa only [sub_eq_add_neg] using sub_eq_zero.mp he)

theorem reciprocal [CompleteSpace E] {m : ℕ} {U : E →L[ℝ] E} {τ : ℝ}
    (ht : τ ≠ 0) (hn : (U-1)^m = 0)
    (hk : WardLaw (generator τ m U) K) (hp : p ⬝ᵥ p = 1)
    (H : E →ₗ[ℝ] E →ₗ[ℝ] V) (hh : ∀ u v, H u v = K (pairAt p) ![u,v])
    (u v : E) : H (U u) v = H u (U v) := by
  have h₀ := pair_balance hp (hk _ (pair_separated hp) (Velocity.balance p))
  have he := balanced_flow (generator_nilpotent (τ := τ) hn) H
    (fun x y => by rw [hh,hh,h₀]) τ u v
  rwa [generator_step ht hn] at he

end UniqueCFT.Rigidity.Ward
end
