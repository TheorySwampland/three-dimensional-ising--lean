module

public import UniqueCFT.Entropy.Pressure.Model
public import UniqueCFT.Entropy.WordTransport

/-! Standardness of the product reference follows from cyclicity on
both sides of the original cut. The finite detector marginal is faithful
because the original vacuum is cyclic on the commuting physical side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open PulseWord.Algebra PulseWord.Algebra.Amplification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P : VonNeumannAlgebra H} {Ω : H} {n : ℕ}

theorem weight_pos (e : Chart F n) (h : Cyclic P Ω) (hp : Apart P F) (i : Fin n) :
    0 < e.spectrum.weights Ω i := by
  refine lt_of_le_of_ne ((e.ray i).weight_nonneg Ω) fun he => ?_
  have hz : e.unit i i Ω = 0 := ((e.ray i).weight_zero_iff Ω).mp he.symm
  exact e.unit_ne i i (h.ext (hp.symm (e.unit_mem i i)) (zero_mem _) fun _ _ => by
    rw [hz, zero_apply])

private theorem coordinate_cyclic {η : Carrier n H} {M : VonNeumannAlgebra (Carrier n H)}
    (h : Cyclic P Ω)
    (hm : ∀ (i j : Fin n) (X : H →L[ℂ] H), X ∈ P →
      ∃ Z ∈ M, Z η = put i (put j (X Ω))) : Cyclic M η := by
  let S := LinearMap.range (orbitMap M η)
  have hv (i j : Fin n) (x : H) : put i (put j x) ∈ S.topologicalClosure := by
    have hc := (put (H := Aux n H) i).continuous.comp (put (H := H) j).continuous
    refine closure_mono ?_ (image_closure_subset_closure_image hc ⟨x,h x,rfl⟩)
    rintro _ ⟨_,⟨X,rfl⟩,rfl⟩
    obtain ⟨Z,hZ,he⟩ := hm i j X.val X.property
    exact ⟨⟨Z,hZ⟩,he⟩
  intro z
  change z ∈ S.topologicalClosure
  rw [decompose z]
  apply Submodule.sum_mem
  intro i _
  rw [decompose (z i), map_sum]
  exact Submodule.sum_mem _ (fun j _ => hv i j _)

variable [NeZero n] (e : Chart F n)

theorem reference_cyclic (h : Cyclic P Ω) (hp : Apart P F) :
    Cyclic (algebra n P) (reference e Ω) := by
  apply coordinate_cyclic h
  intro i j X hX
  let c := (Real.sqrt (e.spectrum.weights Ω j) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (weight_pos e h hp j)).ne'
  let U := diag (Fin n) (diag (Fin n) X) * matrixUnit i j
  have hu : U ∈ algebra n P :=
    mul_mem (le_join_left _ _ (diag_mem _ (diag_mem _ hX))) (le_join_right _ _ (matrixUnit_mem _ _))
  refine ⟨c⁻¹ • U, (algebra n P).toStarSubalgebra.smul_mem hu _, ?_⟩
  rw [smul_apply, show U (reference e Ω) = c • put i (put j (X Ω)) by
    unfold U
    rw [mul_apply_eq_comp, matrixUnit_apply, reference_apply,
      map_smul, map_smul, diag_put, diag_put], inv_smul_smul₀ hc]

theorem reference_dual (h : Cyclic P Ω) (h' : Cyclic P.commutant Ω) (hp : Apart P F) :
    Cyclic (algebra n P).commutant (reference e Ω) := by
  apply coordinate_cyclic h'
  intro i j X hX
  let c := (Real.sqrt (e.spectrum.weights Ω i) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (weight_pos e h hp i)).ne'
  let U := diag (Fin n) (matrixUnit j i * diag (Fin n) X)
  have ha : Apart (lift (Fin n) P) (lift (Fin n) P).commutant := by
    rw [Apart, VonNeumannAlgebra.commutant_commutant]
  have hm : matrixUnit j i * diag (Fin n) X ∈ (lift (Fin n) P).commutant :=
    mul_mem ((apart_ancilla _ P).symm (matrixUnit_mem _ _))
      (lift_apart _ (show Apart P.commutant P from le_rfl) (diag_mem _ hX))
  have hu : U ∈ (algebra n P).commutant :=
    (ampli_apart (Fin n) ha).symm (diag_mem _ hm)
  refine ⟨c⁻¹ • U, (algebra n P).commutant.toStarSubalgebra.smul_mem hu _, ?_⟩
  have he : U (reference e Ω) = c • put i (put j (X Ω)) := by
    apply PiLp.ext
    intro k
    change matrixUnit j i (diag (Fin n) X (reference e Ω k)) = c • put i (put j (X Ω)) k
    rw [matrixUnit_apply, diag_apply, reference_apply, put_apply, WithLp.ofLp_smul, Pi.smul_apply]
    by_cases hk : i = k
    · subst k
      rw [put_apply, ite_eq_left rfl, ite_eq_left rfl, map_smul, map_smul]
    · rw [put_apply, ite_eq_right hk, ite_eq_right (Ne.symm hk), smul_zero, map_zero, map_zero,
        smul_zero]
  rw [smul_apply, he, inv_smul_smul₀ hc]

end UniqueCFT.Entropy.Pressure
end
