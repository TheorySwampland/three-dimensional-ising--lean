module

public import StressTensor.ParityBridge.WindowBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Construct admissible windows from a chamber probe. Conversely,
a separated orbit window avoids both mirror planes uniformly. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open QFTInfra.Foundation QFTModel.Ising3D StressTensor.Separation

variable {d : Fin 4} {R δ : ℝ} {f : Point 2 → ℝ}

private theorem gap_at {x y : Point 2} (hx : δ ≤ x 0 ∧ δ ≤ x 1)
    (hy : δ ≤ y 0 ∧ δ ≤ y 1) {a : Fin 4} (ha : a ≠ 0) :
    2*δ ≤ ‖x - act a y‖ := by
  have h (i : Fin 3) (hi : δ ≤ x i) (hj : δ ≤ y i) (he : act a y i = -y i) :
      2*δ ≤ ‖x - act a y‖ := by
    refine le_trans ?_ (norm_le_pi_norm (x - act a y) i)
    rw [Real.norm_eq_abs, Pi.sub_apply, he]
    exact le_trans (by linarith only [hi,hj]) (le_abs_self _)
  fin_cases a
  · exact (ha rfl).elim
  · exact h 0 hx.1 hy.1 (by norm_num [act])
  · exact h 1 hx.2 hy.2 (by norm_num [act])
  · exact h 0 hx.1 hy.1 (by norm_num [act])

theorem Window.of_chamber (hd : d ≠ 0) (hR : 0 < R) (hf : Continuous f)
    (hs : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) (hδ : 0 < δ)
    (ha : ∀ x, f x ≠ 0 → δ ≤ x 0 ∧ δ ≤ x 1) : Window d R f := by
  refine ⟨hd,hR,hf,hs,2*δ,mul_pos two_pos hδ,fun x y hx hy g b hgb => ?_⟩
  rw [← Orbit.act_distance g (act g x) (act b y), act_twice, ← act_op]
  refine gap_at (ha x hx) (ha y hy) ?_
  intro he
  exact hgb ((op_cancel g b).symm.trans (by rw [he, zero_op]))

theorem Window.of_probe {u : RealTest} (hd : d ≠ 0) (hR : 0 < R) (hf : Probe u)
    (hs : ∀ x, u x ≠ 0 → ‖x‖ ≤ R) : Window d R ⇑u := by
  have hp (x : Point 2) (hx : x ∈ tsupport ⇑u) : 0 < min (x 0) (x 1) :=
    lt_min (hf.chamber x hx).1 (hf.chamber x hx).2
  obtain ⟨r,hr,he⟩ := hf.compact.isCompact.exists_forall_le'
    ((continuous_apply 0).min (continuous_apply 1)).continuousOn hp
  exact Window.of_chamber hd hR u.continuous hs hr fun x hx =>
    le_min_iff.mp (he x (subset_tsupport _ hx))

theorem Window.away (hw : Window d R f) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, f x ≠ 0 → r ≤ |x 0| ∧ r ≤ |x 1| := by
  obtain ⟨r,hr,h⟩ := hw.gap
  refine ⟨r/2,half_pos hr,fun x hx => ?_⟩
  have h0 := h x x hx hx 0 1 (by decide)
  have h1 := h x x hx hx 0 2 (by decide)
  rw [act_zero] at h0 h1
  constructor
  · rw [div_le_iff₀ two_pos]
    refine h0.trans ((pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) zero_le_two)).mpr ?_)
    intro i
    fin_cases i <;> norm_num [act, ← two_mul, abs_mul, Real.norm_eq_abs]
    linarith
  · rw [div_le_iff₀ two_pos]
    refine h1.trans ((pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) zero_le_two)).mpr ?_)
    intro i
    fin_cases i <;> norm_num [act, ← two_mul, abs_mul, Real.norm_eq_abs]
    linarith

end StressTensor.Cone
end
