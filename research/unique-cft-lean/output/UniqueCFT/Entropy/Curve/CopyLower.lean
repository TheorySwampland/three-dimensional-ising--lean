module

public import UniqueCFT.Entropy.Curve.CopyBase

/-! Recover each finite trial in the larger space. The first algebra
acts exactly and the other only has to approximate the two vacuum
vectors for each operator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.RecordCopy

open Filter Topology
open scoped TensorProduct

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private theorem tensored (x : K) {y : ℕ → K} {z : K}
    (hy : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun n => x ⊗ₜ[ℂ] y n) atTop (𝓝 (x ⊗ₜ[ℂ] z)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hy ⊢
  simpa only [dist_eq_norm,← TensorProduct.tmul_sub,TensorProduct.norm_tmul,mul_zero] using
    hy.const_mul ‖x‖

variable [CompleteSpace H] [CompleteSpace K] {J : H →ₗᵢ[ℂ] K}
    {A B : VonNeumannAlgebra H} {C D : VonNeumannAlgebra K} {Ω : H} {t : ℝ}

theorem trial_limit (Ω : H) (ha : ∀ a ∈ A, a ∈ model J C)
    (hb : ∀ b ∈ B, b ∈ (model J D : Set (H →L[ℂ] H)).centralizer.centralizer)
    (u : Trial A B) :
    ∃ v : ℕ → Trial C D,
      Tendsto (fun n => (v n).joint (J Ω)) atTop (𝓝 (J (u.joint Ω))) ∧
      Tendsto (fun n => (v n).reference (J Ω)) atTop
        (𝓝 (TensorProduct.mapIsometry J J (u.reference Ω))) := by
  have ha' (i : Fin u.n) : ∃ X ∈ C, Acts J (u.left i) X := ha _ (u.mem_left i)
  choose X hX hx using ha'
  choose Y hY hy hy' using fun i => recover Ω (hb _ (u.mem_right i))
  refine ⟨fun n => ⟨u.n,X,fun i => Y i n,hX,fun i => hY i n⟩,?_,?_⟩
  · simp only [Trial.joint,map_sum]
    refine tendsto_finsetSum (f := fun i n => X i (Y i n (J Ω)))
      (a := fun i => J (u.left i (u.right i Ω))) Finset.univ fun i _ => ?_
    rw [←(hx i).1]
    exact (X i).continuous.continuousAt.tendsto.comp (hy i)
  simp only [Trial.reference,map_sum]
  refine tendsto_finsetSum
    (f := fun i n => star (X i) (J Ω) ⊗ₜ[ℂ] star (Y i n) (J Ω))
    (a := fun i => J (star (u.left i) Ω) ⊗ₜ[ℂ] J (star (u.right i) Ω)) Finset.univ
    fun i _ => ?_
  rw [←(hx i).2]
  exact tensored _ (hy' i)

theorem lower (hΩ : ‖Ω‖ = 1) (ha : ∀ a ∈ A, a ∈ model J C)
    (hb : ∀ b ∈ B, b ∈ (model J D : Set (H →L[ℂ] H)).centralizer.centralizer)
    (ht : 0 < t) : resolvent Ω A B t ≤ resolvent (J Ω) C D t := by
  apply ciSup_le
  intro u
  obtain ⟨v,hj,hr⟩ := trial_limit Ω ha hb u
  have he : Tendsto (fun n => (inner ℂ (J Ω) ((v n).joint (J Ω))).re) atTop
      (𝓝 (inner ℂ (J Ω) (J (u.joint Ω))).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner hj)
  have hv := (he.const_mul 2).sub (((hj.norm.pow 2).const_mul t).add (hr.norm.pow 2))
  rw [J.inner_map_map,J.norm_map,LinearIsometry.norm_map] at hv
  exact le_of_tendsto hv (Eventually.of_forall fun n =>
    (v n).le_resolvent ((J.norm_map Ω).trans hΩ) ht)

end UniqueCFT.Entropy.PulseWord.Algebra.RecordCopy
end
