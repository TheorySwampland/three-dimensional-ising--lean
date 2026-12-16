module

public import UniqueCFT.Analysis.Rigidity.Profile.Tests
public import UniqueCFT.Analysis.Rigidity.Profile.Coupling

/-! Testing the bilinear rescaling error before applying the inverse
output matrix. This form matches the scalar readings of the local
multiplication defect and the two invisible marker errors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

set_option synthInstance.maxSize 4096

variable {ι τ V W Z : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {b : ℕ} {δ : Gap ι}
    {A : V ≃L[ℝ] V} {E : W ≃L[ℝ] W} {F : Z ≃L[ℝ] Z}
    {G : Grid ι → V →L[ℝ] W →L[ℝ] Z}

omit [Fintype ι] in
theorem slot_diff (v : V) (w : W) (l : Z →ₗ[ℝ] ℝ) (k : List ι) (z : Grid ι) :
    l ((diff k G z) v w) = diff k (fun y => l (G y v w)) z := by
  induction k generalizing z with
  | nil => rfl
  | cons i k ih =>
    rw [diff_cons,diff_cons,sub_apply,sub_apply,
      map_sub,ih,ih]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z]

omit [DecidableEq ι] in
theorem Tested.slot {p : τ → ℕ} {g : τ → Grid ι → V →L[ℝ] W →L[ℝ] Z}
    (h : ∀ v w (l : Z →ₗ[ℝ] ℝ), Tested δ p (fun t z => l (g t z v w))) :
    Tested (V := V →L[ℝ] W →L[ℝ] Z) δ p g :=
  Tested.of_apply (V := V) (W := W →L[ℝ] Z) fun v =>
    Tested.of_apply (V := W) (W := Z) fun w => Tested.of_dual (h v w)

omit [DecidableEq ι] in
theorem slot_change
    (hc : ∀ v w (l : Z →ₗ[ℝ] ℝ), ∃ Q, ∀ p, Control δ Q p
      (fun z => l (F (G (b • z) v w) - G z (A v) (E w)))) :
    ∃ Q, ∀ p, Control δ Q p
      (drift (V := V →L[ℝ] W →L[ℝ] Z) b (coupling A E F) G) := by
  refine Tested.slot (p := id)
    (g := fun _ : ℕ => drift (V := V →L[ℝ] W →L[ℝ] Z) b (coupling A E F) G) ?_
  intro v w l
  obtain ⟨Q,hQ⟩ := hc v w (l.comp F.symm.toLinearEquiv.toLinearMap)
  refine ⟨Q,fun p => ?_⟩
  have he (z : Grid ι) :
      l (drift (V := V →L[ℝ] W →L[ℝ] Z) b (coupling A E F) G z v w) =
      l (F.symm (F (G (b • z) v w) - G z (A v) (E w))) := by
    rw [drift,sub_apply,sub_apply,coupling_apply,map_sub F.symm,F.symm_apply_apply]
  simp only [he]
  exact hQ p

theorem slot_pure
    (hp : ∀ v w (l : Z →ₗ[ℝ] ℝ), ∃ Q, ∀ p i, Control δ Q p
      (diff (List.replicate p i) (fun z => l (G z v w)))) :
    ∃ Q, ∀ p i, Control δ Q p (diff (List.replicate p i) G) := by
  have ht : Tested (V := V →L[ℝ] W →L[ℝ] Z) δ (Prod.fst : ℕ × ι → ℕ)
      (fun t => diff (List.replicate t.1 t.2) G) := by
    apply Tested.slot
    intro v w l
    obtain ⟨Q,hQ⟩ := hp v w l
    refine ⟨Q,fun t => ?_⟩
    simp only [slot_diff]
    exact hQ t.1 t.2
  obtain ⟨Q,hQ⟩ := ht
  exact ⟨Q,fun p i => hQ (p,i)⟩

theorem Scheme.of_slot (hb : 2 ≤ b)
    (hc : ∀ v w (l : Z →ₗ[ℝ] ℝ), ∃ Q, ∀ p, Control δ Q p
      (fun z => l (F (G (b • z) v w) - G z (A v) (E w))))
    (hp : ∀ v w (l : Z →ₗ[ℝ] ℝ), ∃ Q, ∀ p i, Control δ Q p
      (diff (List.replicate p i) (fun z => l (G z v w)))) :
    Scheme (V := V →L[ℝ] W →L[ℝ] Z) b δ (coupling A E F) G := by
  exact ⟨hb,slot_change hc,slot_pure hp⟩

end UniqueCFT.Rigidity.Profile
end
