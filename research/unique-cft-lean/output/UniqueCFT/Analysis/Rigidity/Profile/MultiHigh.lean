module

public import UniqueCFT.Analysis.Rigidity.Profile.MultiTest
public import UniqueCFT.Analysis.Rigidity.Profile.ManyCoupling
public import UniqueCFT.Analysis.Rigidity.Profile.GapFurther

/-! Coordinatewise bounds for arbitrarily many marks yield the three
multilinear bounds. Different basis vectors may use different orders
of the underlying one-coordinate finite differences. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

set_option synthInstance.maxSize 4096

variable {ι κ Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {δ : Gap κ} {c : ℝ} {b : ℕ}
    {A : ∀ i, V i ≃L[ℝ] V i} {F : Z ≃L[ℝ] Z}
    {G : Grid κ → ContinuousMultilinearMap ℝ V Z}

omit [DecidableEq ι] [Fintype κ] in
theorem multi_diff (v : ∀ i, V i) (l : Z →ₗ[ℝ] ℝ) (k : List κ) (z : Grid κ) :
    l (diff k G z v) = diff k (fun y => l (G y v)) z := by
  induction k generalizing z with
  | nil => rfl
  | cons i k ih =>
    rw [diff_cons,diff_cons,sub_apply,map_sub,ih,ih]

variable [∀ i, FiniteDimensional ℝ (V i)] [FiniteDimensional ℝ Z]

omit [DecidableEq κ] in
theorem multi_change (hc : ∀ v (l : Z →ₗ[ℝ] ℝ), ∃ Q, ∀ p, Control δ Q p
    (fun z => l (F (G (b • z) v) - G z (fun i => A i (v i))))) :
    ∃ Q, ∀ p, Control δ Q p
      (drift (V := ContinuousMultilinearMap ℝ V Z) b (manyCoupling A F) G) := by
  refine Tested.of_multi (p := id)
    (G := fun _ : ℕ => drift (V := ContinuousMultilinearMap ℝ V Z) b (manyCoupling A F) G) ?_
  intro v
  apply Tested.of_dual
  intro l
  obtain ⟨Q,hQ⟩ := hc v (l.comp F.symm.toLinearEquiv.toLinearMap)
  refine ⟨Q,fun p => ?_⟩
  have he (z : Grid κ) :
      l (drift (V := ContinuousMultilinearMap ℝ V Z) b (manyCoupling A F) G z v) =
      l (F.symm (F (G (b • z) v) - G z (fun i => A i (v i)))) := by
    rw [drift,sub_apply,manyCoupling_apply,map_sub F.symm,F.symm_apply_apply]
  simp only [he]
  exact hQ p

omit [DecidableEq κ] in
theorem multi_low (h : ∀ v (l : Z →ₗ[ℝ] ℝ), PolynomialBound (fun z => l (G z v))) :
    PolynomialBound (V := ContinuousMultilinearMap ℝ V Z) G := by
  have ht : Late (V := ContinuousMultilinearMap ℝ V Z)
      (fun (_ : Unit) _ => 1) (fun _ _ => G) := by
    apply Late.of_multi
    intro v
    apply Late.of_dual
    intro l
    obtain ⟨Q,K,hK,hk⟩ := h v l
    exact ⟨Q,fun _ => ⟨0,fun _ _ => ⟨K,hK,fun z => by simpa only [one_mul] using hk z⟩⟩⟩
  obtain ⟨Q,hQ⟩ := ht
  obtain ⟨N,hN⟩ := hQ ()
  obtain ⟨K,hK,hk⟩ := hN N le_rfl
  exact ⟨Q,K,hK,fun z => by simpa only [one_mul] using hk z⟩

theorem multi_high (hs : Stable δ c) (hn : ∀ x, 0 ≤ δ.val x)
    (h : ∀ v (l : Z →ₗ[ℝ] ℝ), SeparatedHigh δ (fun z => l (G z v))) :
    SeparatedHigh (V := ContinuousMultilinearMap ℝ V Z) δ G := by
  have ht : Late (V := ContinuousMultilinearMap ℝ V Z)
      (fun (t : ℕ × κ) z => (1+δ.val (realPoint z)) ^ t.1)
      (fun t n => diff (List.replicate n t.2) G) := by
    apply Late.of_multi
    intro v
    apply Late.of_dual
    intro l
    obtain ⟨Q,hQ⟩ := (h v l).stage hs hn
    refine ⟨Q,fun t => ?_⟩
    simp only [multi_diff]
    exact hQ t.1 t.2
  obtain ⟨Q,hQ⟩ := ht
  refine ⟨Q,fun d i => ?_⟩
  obtain ⟨N,hN⟩ := hQ (d,i)
  exact ⟨N,hN N le_rfl⟩

end UniqueCFT.Rigidity.Profile
end
