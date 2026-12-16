module

public import UniqueCFT.Entropy.Phase.Finite
public import UniqueCFT.Entropy.Phase.Action
public import UniqueCFT.Geometry.Wedge.Cocycle

/-! The two finite density ratios give actual surjective isometries
in the original representation. Their action on the vacuum preserves
all norms tested from the smaller corner. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Spectrum

open Geometry.Wedge

variable {H ι κ τ α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι] [Fintype κ] [Fintype τ] [Fintype α]
  {Q P X : VonNeumannAlgebra H} {Ω : H} {A B E : H →L[ℂ] H}
  {R : Spectrum Q ι} {T : Spectrum (join Q X) τ}
  {L : Spectrum P κ} {D : Spectrum (join P X) α}

theorem action_norm_le (R : Spectrum Q ι) (Ω : H) (s : ℝ) (A : H →L[ℂ] H) :
    ‖R.action Ω s A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [action, mul_apply_eq_comp, mul_apply_eq_comp,
    ContinuousLinearMap.norm_map_of_mem_unitary (R.phase_unitary Ω s)]
  exact (A.le_opNorm _).trans_eq (by
    rw [ContinuousLinearMap.norm_map_of_mem_unitary (R.phase_unitary Ω (-s))])

theorem Diagonal.phase_norm (h : R.Diagonal Ω) (s : ℝ) (hA : A ∈ Q) :
    ‖A (R.phase Ω s Ω)‖ = ‖A Ω‖ := by
  have he := h.norm_action (-s) hA
  rw [action, neg_neg, mul_apply_eq_comp, mul_apply_eq_comp,
    ContinuousLinearMap.norm_map_of_mem_unitary (R.phase_unitary Ω (-s))] at he
  exact he

/-- The unitary ratio of the two densities, on the entire Hilbert space. -/
def transport (R : Spectrum Q ι) (T : Spectrum (join Q X) τ) (Ω : H) (s : ℝ) : Motion H :=
  Unitary.linearIsometryEquiv
    ((⟨R.phase Ω s, R.phase_unitary Ω s⟩ : _root_.unitary (H →L[ℂ] H)) *
      ⟨T.phase Ω (-s), T.phase_unitary Ω (-s)⟩)

theorem transport_apply (s : ℝ) (x : H) :
    R.transport T Ω s x = (R.phase Ω s * T.phase Ω (-s)) x := rfl

theorem transport_mem (s : ℝ) : R.phase Ω s * T.phase Ω (-s) ∈ join Q X :=
  mul_mem (le_join_left Q X (R.phase_mem _ _)) (T.phase_mem _ _)

theorem transport_commute (hE : E ∈ (join Q X).commutant) (s : ℝ) :
    R.transport T Ω s (E Ω) = E (R.transport T Ω s Ω) := by
  simp only [transport_apply, ← mul_apply_eq_comp]
  rw [VonNeumannAlgebra.mem_commutant_iff.mp hE _ (transport_mem s)]

theorem transport_action (s : ℝ) (A : H →L[ℂ] H) :
    R.transport T Ω s (T.action Ω s A Ω) = R.action Ω s A (R.transport T Ω s Ω) := by
  simp only [transport_apply, action, ← mul_apply_eq_comp, mul_assoc]
  rw [← mul_assoc (T.phase Ω (-s)) (T.phase Ω s), ← phase_add, neg_add_cancel,
    phase_zero, one_mul, ← mul_assoc (R.phase Ω (-s)) (R.phase Ω s), ← phase_add,
    neg_add_cancel, phase_zero, one_mul]

theorem transport_norm (hR : R.Diagonal Ω) (hT : T.Diagonal Ω) (s : ℝ)
    (hA : A ∈ Q) : ‖A (R.transport T Ω s Ω)‖ = ‖A Ω‖ := by
  have h := hT.phase_norm (-s)
    (le_join_left Q X (mul_mem hA (R.phase_mem Ω s)))
  rw [transport_apply, mul_apply_eq_comp]
  simpa only [mul_apply_eq_comp] using h.trans (hR.phase_norm s hA)

/-- A concrete witness for comparing the two finite corners. -/
def witness (hR : R.Diagonal Ω) (hT : T.Diagonal Ω) (hp : P ≤ Q)
    (hA : A ∈ P) (hB : B ∈ Q) (hE : E ∈ (join Q X).commutant) (s K : ℝ)
    (hK : ‖A‖ + ‖E‖ ≤ K) :
    Corner.Witness Ω (T.action Ω s B Ω) (D.action Ω s A Ω) (E Ω)
      (dist (R.action Ω s B Ω) (L.action Ω s A Ω)) K
      (dist (R.ratio T Ω s) (L.ratio D Ω s)) where
  U := R.transport T Ω s
  V := L.transport D Ω s
  A := L.action Ω s A
  B := R.action Ω s B
  E := E
  exterior := rfl
  commuteU := transport_commute hE s
  commuteV := transport_commute (anti (join_mono hp le_rfl) hE) s
  upper := transport_action _ _
  lower := transport_action _ _
  state := by
    rw [dist_eq_norm, dist_eq_norm, ← sub_apply, ← sub_apply]
    exact transport_norm hR hT s (sub_mem (R.action_mem Ω s hB) (hp (L.action_mem Ω s hA)))
  bound := (add_le_add (L.action_norm_le Ω s A) le_rfl).trans hK
  defect := le_rfl

end UniqueCFT.Entropy.PulseWord.Algebra.Spectrum
end
