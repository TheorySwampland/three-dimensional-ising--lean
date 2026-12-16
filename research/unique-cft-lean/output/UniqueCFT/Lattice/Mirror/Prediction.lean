module

public import UniqueCFT.Lattice.Mirror.Project
public import UniqueCFT.Lattice.Mirror.Cover.Predict
public import UniqueCFT.Lattice.ExternalField.Separated

/-! Conditional shell prediction transfers a bound for two unit-bounded
shell tests to a relative bound for arbitrary inside and outside tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Mixing IsingI.Harnack

/-- Relative mixing in the mirror-odd channel. The outer reading may
depend on the entire available exterior. -/
def RelativeBound (N : ℕ) (i : Fin 3) (r R : ℕ) (evenSpin : Bool) (cost : ℝ) : Prop :=
  let J := coupling (graph (box N))
  ∀ F H : (↥(box N) → Bool) → ℝ,
    SpinLocal (Mixing.inside (box N) 0 r) F → SpinLocal (outside (box N) 0 R) H →
    (∀ σ, F (σ ∘ (foldedBox N i).flip) = -F σ) →
    (evenSpin = true → ∀ σ, F (fun x => !(σ x)) = F σ) →
    |DSS.average J 0 (fun σ => F σ * H σ)| ≤
      cost * DSS.average J 0 (fun σ => |F σ|) * DSS.average J 0 (fun σ => |H σ|)

theorem RelativeBound.mono {N : ℕ} {i : Fin 3} {r R : ℕ} {evenSpin : Bool} {c d : ℝ}
    (h : RelativeBound N i r R evenSpin c) (hcd : c ≤ d) :
    RelativeBound N i r R evenSpin d := by
  intro F H hf hh ho he
  refine (h F H hf hh ho he).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcd (average_abs_nonneg _ _ _)) (average_abs_nonneg _ _ _)

/-- A common separation factor controls both conditional expectations.
The loss is independent of the number of sites inspected by the tests. -/
theorem exists_prediction (ν : CriticalState) :
    ∃ k : ℕ, 2 ≤ k ∧
      ∀ (r s t R : ℕ), 0 < r → k * r ≤ s → s ≤ t → k * t ≤ R →
      ∀ (N : ℕ) (i : Fin 3) (evenSpin : Bool) (c : ℝ),
        ShellBound N i s t evenSpin c → RelativeBound N i r R evenSpin (4 * c) := by
  obtain ⟨k, hk, hex⟩ := exists_exterior_two ν
  refine ⟨k, hk, ?_⟩
  intro r s t R hr hs hst ht N i evenSpin c h F H hf hh ho he
  let D := box N
  let J := coupling (graph D)
  have hk' : 0 < k := by omega
  have hrs := (Nat.le_mul_of_pos_left r hk').trans hs
  have htR := (Nat.le_mul_of_pos_left t hk').trans ht
  have ht' := (hr.trans_le hrs).trans_le hst
  have h₁ := hex D 0 r hr (Mixing.inside D 0 r) (surface D 0 s)
    (fun _ hx => Mixing.mem_inside.mp hx) (fun _ hx => hs.trans (mem_surface.mp hx).ge) 0
  have h₂ := hex D 0 t ht' (surface D 0 t) (outside D 0 R)
    (fun _ hx => (mem_surface.mp hx).le) (fun _ hx => ht.trans (mem_outside.mp hx)) 0
  have ha := project_bound_of_crossRatio J _ _ F h₁ (by norm_num) hf
  have hb := project_bound_of_crossRatio J _ _ H (crossRatio_reverse h₂) (by norm_num) hh
  have ho' := project_odd i s F ho
  have he' := fun hspin : evenSpin = true => project_even J (surface D 0 s) F (he hspin)
  have hpred := h.scale (mul_nonneg (by norm_num) (average_abs_nonneg J 0 F))
    (mul_nonneg (by norm_num) (average_abs_nonneg J 0 H))
    ha hb (project_onShell J s F) (project_onShell J t H) ho' he'
  rw [← average_project_pair D 0 s t hst F H (hf.mono (inside_mono D 0 r hrs))
    (hh.mono (outside_anti D 0 t htR))]
  refine hpred.trans_eq ?_
  dsimp only [J, D]
  ring

end UniqueCFT.Mirror
end
