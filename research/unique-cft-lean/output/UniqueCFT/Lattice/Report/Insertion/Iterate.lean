module

public import UniqueCFT.Analysis.Scaling.Instrument

/-! Compact derivatives seen after a change of coordinates fixing the
instrument subspace. The coordinate map need not be idempotent on the
ambient space. A correction in the instrument range remains invisible
after every number of iterations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Scaling

open Filter
open scoped Topology

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B Q : E →L[ℝ] E} {I : D → E} {C : D → D} {p : D → ℝ} {M ρ : ℝ}

theorem instrument_power (hA : ∀ d, A (I d) = I (C d))
    (hB : ∀ x, ∃ d, A x - B x = I d) (x : E) (n : ℕ) :
    instrument I ((A^n) x) = instrument I ((B^n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := instrument_invariant hA ((A^n) x - (B^n) x)
      (by rw [map_sub,ih,sub_self])
    rw [map_sub,map_sub,sub_eq_zero] at hh
    obtain ⟨d,hd⟩ := hB ((B^n) x)
    have he := congrArg (instrument I) hd
    rw [map_sub,instrument_apply,sub_eq_zero] at he
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
    exact hh.trans he

theorem observed_power (hQ : ∀ d, Q (I d) = I d) (hA : ∀ d, A (I d) = I (C d))
    (hB : ∀ x, ∃ d, A x - B x = I d) (x : E) (n : ℕ) :
    instrument I (Q ((A^n) x)) = instrument I (Q ((B^n) x)) := by
  have hh := instrument_invariant (C := id) hQ ((A^n) x - (B^n) x)
    (by rw [map_sub,instrument_power hA hB,sub_self])
  rwa [map_sub,map_sub,sub_eq_zero] at hh

theorem observed_decay (hc : IsCompactOperator A) (he : ∀ x, A x = B (Q x))
    (hQ : ∀ d, Q (I d) = I d) (hB : ∀ d, B (I d) = I (C d))
    (hM : 0 ≤ M) (hp : 0 ≤ ρ) (hr : ρ < 1)
    (hb : ∀ d, ‖I d‖ ≤ M * p d) (hd : ∀ d, p (C d) ≤ ρ * p d) :
    ∀ x, instrument I (Q x) = 0 → Tendsto (fun n : ℕ => (A^n) x) atTop (𝓝 0) := by
  intro x hx
  have hA (d) : A (I d) = I (C d) := by rw [he,hQ,hB]
  have hz : instrument I (A x) = 0 := by
    rw [he]
    exact instrument_invariant hB _ hx
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact (instrument_decay hc hM hp hr hb hd hA (A x) hz).congr fun n => by
    rw [pow_succ,mul_apply_eq_comp]

end UniqueCFT.Scaling
end
