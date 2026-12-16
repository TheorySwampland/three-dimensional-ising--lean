module

public import UniqueCFT.Lattice.Report.Null.Symmetry

/-! Equivariance of a real section and the absence of real states of
a prescribed joint parity both survive extension of scalars. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open scoped TensorProduct

variable (A : Type) [CommRing A] [Algebra ℝ A] {E H : Type}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H]

theorem base_section {S : Module.End ℝ E} {T : Module.End ℝ H} {U : H →ₗ[ℝ] E}
    (h : ∀ x, S (U x) = U (T x)) :
    ∀ x, S.baseChange A (U.baseChange A x) = U.baseChange A (T.baseChange A x) := by
  have he : S.comp U = U.comp T := LinearMap.ext h
  have hh := congrArg (LinearMap.baseChange A) he
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at hh
  exact LinearMap.congr_fun hh

theorem base_parity {T J : Module.End ℝ H} {k : ℕ}
    (h : ∀ x, (1 + ((-1:ℝ)^k) • J : Module.End ℝ H) ((1+T) x) = 0) :
    ∀ x, (1 + ((-1:A)^k) • J.baseChange A : Module.End A (A ⊗[ℝ] H))
      ((1 + T.baseChange A : Module.End A (A ⊗[ℝ] H)) x) = 0 := by
  have he : (1 + ((-1:ℝ)^k) • J : Module.End ℝ H).comp (1+T) = 0 := LinearMap.ext h
  have hh := congrArg (LinearMap.baseChange A) he
  simp only [LinearMap.baseChange_comp,LinearMap.baseChange_add,LinearMap.baseChange_one,
    LinearMap.baseChange_smul,LinearMap.baseChange_zero] at hh
  rw [← algebraMap_smul A ((-1:ℝ)^k),map_pow,map_neg,map_one] at hh
  exact LinearMap.congr_fun hh

end UniqueCFT.Report.Null
end
