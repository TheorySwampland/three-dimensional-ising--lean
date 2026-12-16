module

public import UniqueCFT.Analysis.Modular.Generation.Pair
public import UniqueCFT.Analysis.Modular.Intertwine

/-! Modular motion on two distinct Hilbert spaces. A continuous linear
map intertwining the bounded transforms intertwines each clamped
generator and hence the modular motions on all vectors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter Complex ContinuousLinearMap
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : E →L[ℂ] H} {A : E →L[ℂ] E} {B : H →L[ℂ] H}
    {S : StandardSubspace E} {T : StandardSubspace H}

private theorem intertwine_exp_between (h : ∀ x, U (A x) = B (U x)) (x : E) :
    U (NormedSpace.exp A x) = NormedSpace.exp B (U x) := by
  have he (n : ℕ) : U ((A^n) x) = (B^n) (U x) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
    | succ n ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,h,ih]
  have h₁ := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL
    (ContinuousLinearMap.apply ℂ E x)).mapL U
  have h₂ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).mapL
    (ContinuousLinearMap.apply ℂ H (U x))
  apply HasSum.unique _ h₂
  refine h₁.congr_fun fun n => ?_
  symm
  change U (((n.factorial : ℂ)⁻¹ • A ^ n) x) = ((n.factorial : ℂ)⁻¹ • B ^ n) (U x)
  rw [smul_apply,map_smul,he,smul_apply]

theorem motion_of_transform (h : ∀ x, U (transform S x) = transform T (U x))
    (t : ℝ) (x : E) : U (motion S t x) = motion T t (U x) := by
  refine tendsto_nhds_unique (((U.continuous.tendsto _).comp (tendsto_orbit S t x)).congr ?_)
    (tendsto_orbit T t (U x))
  intro n
  apply intertwine_exp_between
  intro y
  have he : U (generator S n y) = generator T n (U y) :=
    intertwine_cfc_between (S := S) (T := T) (B := U.restrictScalars ℝ) h
      (frequency_continuous n) y
  simp only [smul_apply,← Complex.coe_smul,map_smul,he]

theorem motion_of_graph_pair (S : StandardSubspace E) (T : StandardSubspace H)
    (U V : E →L[ℂ] H)
    (h : ∀ x y, Graph S x y → Graph T (U x) (V y))
    (h' : ∀ z w, Graph T z w → Graph S (adjoint U z) (adjoint V w)) (t : ℝ) (x : E) :
    U (motion S t x) = motion T t (U x) :=
  motion_of_transform (fun x => (transform_of_graph_pair S T U V h h' x).1.symm) t x

end UniqueCFT.Modular
end
