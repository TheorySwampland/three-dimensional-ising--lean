module

public import UniqueCFT.Observation.Overlap.Noise
public import UniqueCFT.Lattice.Observation.Gibbs

/-! Local fields from orthogonal reports. The auxiliary array is extended
by zero outside its active cells. A local projection of the true input
may omit every summand orthogonal to the retained model directions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open Observation Observation.Gibbs Observation.Mixture
open ConstructiveQFT.Model.Ising3D.ScalingLimit (DSS.sgn)
open scoped RealInnerProductSpace Classical

variable {V U I B E : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset V}

/-- Extend an array on the active sites by zero on the remaining sites. -/
def extendDirection (w : ↥S → E) (x : V) : E :=
  if h : x ∈ S then w ⟨x, h⟩ else 0

omit [InnerProductSpace ℝ E] in
theorem extendDirection_apply (w : ↥S → E) (x : ↥S) :
    extendDirection w x.val = w x := by simp [extendDirection, x.property]

/-- A local site reads both the exterior data and fresh independent noise. -/
def joinedDirection (v : V → B) (w : ↥S → E) (e : U ↪ V) (x : U) : WithLp 2 (B × E) :=
  WithLp.toLp 2 (v (e x), extendDirection w (e x))

omit [InnerProductSpace ℝ B] [InnerProductSpace ℝ E] in
theorem joinedDirection_sq (v : V → B) (w : ↥S → E) (e : U ↪ V) (x : U) :
    ‖joinedDirection v w e x‖ ^ 2 = ‖v (e x)‖ ^ 2 + ‖extendDirection w (e x)‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

variable {v : V → B} {w : ↥S → E}

/-- Orthogonality is preserved by the simultaneous observation. -/
theorem joinedDirection_orthogonal (hv : Signal.Orthogonal v) (hw : Signal.Orthogonal w)
    (e : U ↪ V) : Signal.Orthogonal (joinedDirection v w e) := by
  intro i j hij
  have he := e.injective.ne hij
  rw [joinedDirection, joinedDirection, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, hv he, zero_add]
  by_cases hi : e i ∈ S
  · by_cases hj : e j ∈ S
    · simp only [extendDirection, hi, hj, ↓reduceDIte]
      exact hw (fun h => he (congrArg Subtype.val h))
    · simp [extendDirection, hj]
  · simp [extendDirection, hi]

theorem field_id [Fintype V] (v : V → B) (y : B) (x : V) :
    field id v y x = ⟪v x, y⟫ := by
  rw [field, Finset.sum_eq_single x]
  · exact ite_eq_left rfl
  · exact fun i _ hi => ite_eq_right hi
  · simp

theorem field_subtype (w : ↥S → E) (z : E) (x : V) :
    field (Subtype.val : ↥S → V) w z x = ⟪extendDirection w x, z⟫ := by
  by_cases hx : x ∈ S
  · let i : ↥S := ⟨x, hx⟩
    have hi (j : ↥S) : j.val = x ↔ j = i := by
      change j.val = i.val ↔ j = i
      rw [Subtype.ext_iff]
    simp [field, hi, extendDirection, hx, i]
  · have hi (j : ↥S) : j.val ≠ x := fun h => hx (h ▸ j.property)
    simp [field, hi, extendDirection, hx]

variable [Fintype V] [Fintype U]

/-- Removing invisible input terms does not change the updated field
at this site. The noise is identical in the two calculations. -/
theorem joined_field {Ω : Type*} {P Q : Ω → B} {e : U ↪ V} {i : U}
    (he : ∀ σ, ⟪v (e i), P σ⟫ = ⟪v (e i), Q σ⟫)
    (z : (Ω × B) × E) :
    (field id v (report P z.1) + field (Subtype.val : ↥S → V) w z.2) (e i) =
      field id (joinedDirection v w e) (joinedReport Q z) i := by
  rw [Pi.add_apply, field_id, field_subtype, field_id, joinedDirection, joinedReport,
    WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  simp only [report, inner_add_right, he]

/-- A finite subarray of an orthogonal family is orthogonal. -/
theorem restrict_orthogonal {a : I → B} (ha : Signal.Orthogonal a) (S : Finset I) :
    Signal.Orthogonal (fun i : ↥S => a i.val) :=
  fun _ _ h => ha (fun e => h (Subtype.ext e))

/-- All input spins capable of influencing the given scalar readout
are retained. The observation of the exterior can have arbitrary signs. -/
theorem inner_restrict_signal [Fintype I] {S : Finset I} {a : I → B} {b : B}
    (ha : ∀ i, i ∉ S → ⟪b, a i⟫ = 0) (σ : I → Bool) :
    ⟪b, Signal.linear a (spin id) σ⟫ =
      ⟪b, Signal.linear (fun i : ↥S => a i.val) (spin Subtype.val) σ⟫ := by
  simp only [Signal.linear, inner_sum, real_inner_smul_right, spin, id_eq]
  rw [Finset.sum_coe_sort S (fun i => DSS.sgn (σ i) * ⟪b, a i⟫)]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [ha i hi, mul_zero]

end UniqueCFT.Overlap
end
