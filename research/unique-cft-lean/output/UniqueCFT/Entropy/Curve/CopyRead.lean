module

public import UniqueCFT.Entropy.Curve.CopyEmbed
public import UniqueCFT.Entropy.Curve.CopyUpper
public import UniqueCFT.Entropy.Curve.CopyLower

/-! Compression of a matrix over a spectator algebra is a sum of
diagonal entries with the original projections. This also handles a
spectator with infinite dimension and a record with null outcomes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Amplification RecordCopy Set MeasureTheory Kosaki

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem RecordCopy.model_mono {J : H →ₗᵢ[ℂ] K} {C D : VonNeumannAlgebra K}
    (h : C ≤ D) : model J C ≤ model J D := by
  rintro _ ⟨X,hX,hx⟩
  exact ⟨X,h hX,hx⟩

namespace RecordChart

variable {E A P : VonNeumannAlgebra H} {n : ℕ} [NeZero n] (e : RecordChart E n)
    {Ω : H} {X : Space (Fin n) H →L[ℂ] Space (Fin n) H}

theorem diagonal_action (ha : Apart A E) (hX : X ∈ ampli (Fin n) A) (v : H) (i : Fin n) :
    e.p i (X (e.embed v) i) = (e.p i * entry X i i) v := by
  have hx : X (e.embed v) i = ∑ j, entry X i j (e.p j v) := by
    simpa only [blocks_entry,e.embed_at] using blocks_apply (entry X) (e.embed v) i
  have hm (j : Fin n) : e.p i * entry X i j * e.p j =
      if i = j then e.p i * entry X i j else 0 := by
    have hc := VonNeumannAlgebra.mem_commutant_iff.mp (ha (entry_mem hX i j)) _ (e.mem i)
    rw [hc,mul_assoc,e.mul,mul_ite,mul_zero]
  rw [hx,map_sum,Finset.sum_eq_single i]
  · rw [←mul_apply_eq_comp,←mul_apply_eq_comp,hm,ite_eq_left rfl]
  · intro j _ hj
    rw [←mul_apply_eq_comp,←mul_apply_eq_comp,hm,ite_eq_right hj.symm,zero_apply]
  · simp

theorem pull_eq (ha : Apart A E) (hX : X ∈ ampli (Fin n) A) :
    pull e.embed X = ∑ i, e.p i * entry X i i := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro z
  rw [←inner_pull,PiLp.inner_apply,sum_apply,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e.embed_at,←ContinuousLinearMap.adjoint_inner_left,←ContinuousLinearMap.star_eq_adjoint,
    e.adjoint,e.diagonal_action ha hX]

theorem pull_mem (ha : Apart A E) (X : Space (Fin n) H →L[ℂ] Space (Fin n) H)
    (hX : X ∈ ampli (Fin n) A) : pull e.embed X ∈ join E A := by
  rw [e.pull_eq ha hX]
  exact sum_mem fun i _ =>
    mul_mem (le_join_left _ _ (e.mem i)) (le_join_right _ _ (entry_mem hX i i))

theorem resolvent_join (hΩ : ‖Ω‖ = 1) (hp : Apart P E) (ha : Apart A E)
    {t : ℝ} (ht : 0 < t) :
    resolvent Ω P (join E A) t =
      resolvent (e.embed Ω) (lift (Fin n) P) (ampli (Fin n) A) t := by
  refine le_antisymm (RecordCopy.lower hΩ (e.spectator_mem hp) ?_ ht)
    (RecordCopy.upper hΩ (e.spectator_of_mem hp) (e.pull_mem ha) ht)
  exact fun _ hx => generated (A := E) (B := A)
    (fun a h => model_mono (le_join_right _ _) (e.record_mem a h))
    (fun a h => model_mono (le_join_left _ _) (e.spectator_mem ha a h)) hx

theorem mutual_join (hΩ : ‖Ω‖ = 1) (hp : Apart P E) (ha : Apart A E) :
    mutualInfo Ω P (join E A) =
      mutualInfo (e.embed Ω) (lift (Fin n) P) (ampli (Fin n) A) := by
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun t ht => congrArg (fun x => x - 1/(1+t)) (e.resolvent_join hΩ hp ha ht)

theorem mutual_record (hΩ : ‖Ω‖ = 1) (hp : Apart P E) :
    mutualInfo Ω P E =
      mutualInfo (e.embed Ω) (lift (Fin n) P) (ancilla (Fin n) H) := by
  let T := (full H).commutant
  have ht : T ≤ E := by
    simpa only [VonNeumannAlgebra.commutant_commutant] using
      anti (show E.commutant ≤ full H from fun _ _ => trivial)
  have hp' : Apart T E := anti (show E ≤ full H from fun _ _ => trivial)
  have h₁ : join E T = E :=
    le_antisymm (join_le.mpr ⟨le_rfl,ht⟩) (le_join_left _ _)
  have h₂ : ampli (Fin n) T = ancilla (Fin n) H :=
    le_antisymm (join_le.mpr ⟨lift_apart _ (show Apart T (full H) from le_rfl),le_rfl⟩)
      (le_join_right _ _)
  simpa only [h₁,h₂] using e.mutual_join hΩ hp hp'

end RecordChart
end UniqueCFT.Entropy.PulseWord.Algebra
end
