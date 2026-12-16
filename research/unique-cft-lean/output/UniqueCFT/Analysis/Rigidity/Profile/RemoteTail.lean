module

public import UniqueCFT.Analysis.Rigidity.Profile.RemoteGrid
public import UniqueCFT.Analysis.Rigidity.Profile.RemoteStencil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A lattice exterior bound with any fixed polynomial loss in
the mesh implies an integrable continuum tail. The interpolation
order is chosen after the mesh exponent has been fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Set

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {b : ℕ} {C : V ≃L[ℝ] V} {f : Grid (Option ι × Fin 3) → V}
    {S : Set (Config ι)} {D ε : ℝ}

theorem Scheme.remote (h : Scheme b (separation (Option ι)) C f)
    (hS : IsCompact S) (hδ : S ⊆ (separation ι).region) (hD : 0 < D) (he : 0 < ε)
    (hu : ∀ R : ℝ, 0 < R → ∃ Q : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ k y u, ‖site b k y‖ ≤ R → 1+2*R ≤ ‖site b k u‖ →
        ‖normalized C f k (extendGrid y u)‖ ≤ K*((b:ℝ)^k)^Q/‖site b k u‖^(D+ε)) :
    ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧ ∀ x ∈ S, ∀ z : Vector, R < ‖z‖ →
      ‖kernel b C f (extend x z)‖ ≤ M/‖z‖^(D+ε/2) := by
  obtain ⟨A,hA⟩ := hS.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let R := max 1 (A+1)
  have hr : 1 ≤ R := le_max_left _ _
  obtain ⟨Q,K,hK,hk⟩ := hu R (zero_lt_one.trans_le hr)
  obtain ⟨m,hm,hg⟩ := remote_exponent Q he
  obtain ⟨B,hB,hb⟩ := h.remote_grid hr hD he hK hk hg
  obtain ⟨j,hj⟩ := h.remote_stencil hS hδ
  let p := 2*m*(j+⌈D+ε/2⌉₊)
  obtain ⟨U,E,hU,hE,hw⟩ := hj p
  let T := max (max (2+2*R) E) ((max E (b:ℝ)*(b:ℝ))^m)
  have ht : 2+2*R ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨T,U*B+U,by linarith,by positivity,?_⟩
  intro x hx z hz
  have hz' := ht.trans hz.le
  have h₁ : E ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hz.le
  obtain ⟨n,hn,hl,hu'⟩ := remote_mesh h.base hm hE ((le_max_right _ _).trans hz.le)
  have h₂ : ‖x‖ ≤ R-1 := by
    have h₀ : ‖x‖ ≤ A := hA x hx
    linarith only [h₀,show A+1 ≤ R from le_max_right _ _]
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp hn
  have hp := hE.trans h₃
  have h₅ := (one_le_pow₀ hp).trans hl
  have h₆ := zero_lt_one.trans_le h₅
  have h₇ := zero_lt_one.trans_le hp
  refine (hw n x hx z h₃ h₁ (B/‖z‖^(D+ε/2)) (by positivity)
    (hb n x z h₂ hz' h₄ hl hu')).trans ?_
  rw [add_div,←mul_div_assoc]
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (pow_pos h₇ p) (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left (remote_order hp h₅ hu') hU

end UniqueCFT.Rigidity.Profile
end
