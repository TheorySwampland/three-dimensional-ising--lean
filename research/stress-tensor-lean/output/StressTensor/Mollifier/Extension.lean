module

public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! A finite-order reading descends to its derivative data on the common
compact set. This elementary extension lemma also applies to scalar tests
and avoids assuming any linearity on unconstrained tensor fields. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mollifier

theorem extend {α E : Type*} [Nonempty α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : α → E) (L : α → ℝ)
    (hl : ∀ x y c, ∃ z, J z = J x - c • J y ∧ L z = L x - c * L y)
    {C : ℝ} (hb : ∀ x, |L x| ≤ C * ‖J x‖) :
    ∃ T : E →L[ℝ] ℝ, ∀ x, T (J x) = L x := by
  classical
  obtain ⟨x⟩ := ‹Nonempty α›
  obtain ⟨o,ho,ho'⟩ := hl x x 1
  rw [one_smul,sub_self] at ho
  rw [one_mul,sub_self] at ho'
  let U : Submodule ℝ E :=
    { carrier := Set.range J
      zero_mem' := ⟨o,ho⟩
      add_mem' := by
        rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
        obtain ⟨z,hz,_⟩ := hl x y (-1)
        exact ⟨z,by simpa using hz⟩
      smul_mem' := by
        rintro c _ ⟨y,rfl⟩
        obtain ⟨z,hz,_⟩ := hl o y (-c)
        exact ⟨z,by simpa [ho] using hz⟩ }
  have hu (u : U) : ∃ x, J x = u.val := u.property
  choose a ha using hu
  have hev (x y : α) (he : J x = J y) : L x = L y := by
    obtain ⟨z,hz,hz'⟩ := hl x y 1
    have h := hb z
    rw [hz',one_mul,hz,one_smul,he,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  have hval (u : U) (x : α) (he : J x = u.val) : L (a u) = L x :=
    hev _ _ ((ha _).trans he.symm)
  let l : U →ₗ[ℝ] ℝ :=
    { toFun := L ∘ a
      map_add' := by
        intro u v
        obtain ⟨z,hz,hz'⟩ := hl (a u) (a v) (-1)
        exact (hval (u+v) z (by simpa [ha] using hz)).trans (by simpa using hz')
      map_smul' := by
        intro c u
        obtain ⟨z,hz,hz'⟩ := hl o (a u) (-c)
        exact (hval (c • u) z (by simpa [ha,ho] using hz)).trans (by simpa [ho'] using hz') }
  let l' := l.mkContinuous C (by
    intro u
    change ‖L (a u)‖ ≤ C * ‖u.val‖
    rw [Real.norm_eq_abs,← ha]
    exact hb _)
  obtain ⟨T,hT,_⟩ := exists_extension_norm_eq U l'
  refine ⟨T,fun y => ?_⟩
  let v : U := ⟨J y,⟨y,rfl⟩⟩
  exact (hT v).trans (hval v y rfl)

end StressTensor.Mollifier
end
