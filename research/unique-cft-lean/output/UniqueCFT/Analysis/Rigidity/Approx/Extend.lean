module

public import UniqueCFT.Analysis.Rigidity.Approx.Adjoin
public import UniqueCFT.Analysis.Rigidity.Approx.FromPoly

/-! The last variable is carried unchanged through the lower-dimensional
coordinate map. Differentiating the new equation in that variable
therefore amounts to ordinary polynomial differentiation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {σ δ τ ι J : Type} [Finite σ] [Finite δ]
    {a : σ → MvPowerSeries δ ℂ}

def over (a : σ → MvPowerSeries δ ℂ) : Option σ → MvPowerSeries (Option δ) ℂ
  | none => X none
  | some i => rename some (a i)

omit [Finite σ] in
theorem over_center (ha : ∀ i, constantCoeff (a i) = 0) :
    ∀ i, constantCoeff (over a i) = 0 := by
  rintro (_|i)
  · exact constantCoeff_X _
  rw [over,constantCoeff_rename,ha]

omit [Finite σ] in
theorem over_conv (ha : ∀ i, Conv (a i)) : ∀ i, Conv (over a i) := by
  rintro (_|i)
  · exact Conv.X _
  exact (ha i).rename some

theorem over_poly (ha : ∀ i, constantCoeff (a i) = 0)
    (p : Polynomial (MvPowerSeries σ ℂ)) :
    subst (over a) (fromPoly p) =
      fromPoly (p.map (substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero ha)).toRingHom) := by
  have hh := hasSubst_of_constantCoeff_zero ha
  have ho := over_center ha
  have he : (substAlgHom (R := ℂ)
      (hasSubst_of_constantCoeff_zero (fun i => ho (some i)))).toRingHom =
      (rename some).toRingHom.comp (substAlgHom (R := ℂ) hh).toRingHom := by
    apply RingHom.ext
    intro f
    change substAlgHom _ f = rename some (substAlgHom hh f)
    rw [substAlgHom_apply,substAlgHom_apply,rename_eq_subst,
      subst_comp_subst_apply hh (HasSubst.X_comp _)]
    simp only [over,rename_eq_subst]
  rw [fromPoly_subst _ ho,he,fromPoly_eq_eval₂,Polynomial.eval₂_map]
  rfl

theorem over_derivative (ha : ∀ i, constantCoeff (a i) = 0)
    (p : Polynomial (MvPowerSeries σ ℂ)) :
    pderiv none (subst (over a) (fromPoly p)) = subst (over a) (fromPoly p.derivative) := by
  rw [over_poly ha,over_poly ha,pderiv_none_fromPoly,Polynomial.derivative_map]

variable {F : ι → MvPowerSeries (Option σ) ℂ} {Z : Option σ → MvPowerSeries τ ℂ}
    {B : J → MvPowerSeries σ ℂ} {s : MvPowerSeries σ ℂ}
    {p : Polynomial (MvPowerSeries σ ℂ)}

theorem Resolution.extend (D : Resolution B (fun i => Z (some i)))
    (hz : ∀ i, constantCoeff (Z i) = 0)
    (hc : ∀ i, Conv (p.coeff i)) (hs : Conv s)
    (hp : subst Z (fromPoly p) = 0) (hd : subst Z (fromPoly p.derivative) ≠ 0)
    (hn : subst (fun i => Z (some i)) s ≠ 0)
    (hr : ∀ y : Option σ → MvPowerSeries τ ℂ, (∀ i, constantCoeff (y i) = 0) →
      subst (fun i => y (some i)) s ≠ 0 → subst y (fromPoly p) = 0 →
      (∀ j, subst (fun i => y (some i)) (B j) = 0) → ∀ i, subst y (F i) = 0) :
    Nonempty (Resolution F Z) := by
  let W : Option D.vars → MvPowerSeries τ ℂ := fun i => i.elim (Z none) D.W
  have hW : ∀ i, constantCoeff (W i) = 0 := by
    rintro (_|i)
    · exact hz none
    exact D.triangle.centered i
  let q := subst (over D.A) (fromPoly p)
  have h₀ := over_center D.centered
  have h₁ := over_conv D.conv
  have h₂ := hasSubst_of_constantCoeff_zero h₀
  have h₃ := hasSubst_of_constantCoeff_zero hW
  have h₄ := hasSubst_of_constantCoeff_zero D.centered
  have hL : ∀ i, subst W (over D.A i) = Z i := by
    rintro (_|i)
    · exact subst_X h₃ none
    rw [over,subst_rename_some hW]
    exact D.lift i
  have hq : subst W q = 0 := by
    unfold q
    rw [subst_comp_subst_apply h₂ h₃,funext hL,hp]
  have hq' : subst W (pderiv none q) ≠ 0 := by
    unfold q
    rw [over_derivative D.centered,subst_comp_subst_apply h₂ h₃,funext hL]
    exact hd
  let s' := rename some (D.s * subst D.A s)
  have ht : Triangular D.g D.j (fun i => W (some i)) := D.triangle
  refine ⟨⟨Option D.vars,D.n+1,Triangular.appendEquations D.g q,
    Triangular.appendIndex D.j,W,ht.append hW ((Conv.fromPoly hc).subst h₁ h₀) hq hq',
    over D.A,h₁,h₀,hL,s',(D.conv_s.mul (hs.subst D.conv D.centered)).rename some,?_,?_⟩⟩
  · unfold s'
    rw [subst_rename_some hW]
    change subst D.W (D.s * subst D.A s) ≠ 0
    have hw := hasSubst_of_constantCoeff_zero D.triangle.centered
    rw [subst_mul hw,subst_comp_subst_apply h₄ hw,funext D.lift]
    exact mul_ne_zero D.ne hn
  intro w hw hne hg
  let v := fun i => w (some i)
  have hv : ∀ i, constantCoeff (v i) = 0 := fun i => hw (some i)
  have hv' := hasSubst_of_constantCoeff_zero hv
  have hw' := hasSubst_of_constantCoeff_zero hw
  have hY : (fun i => subst w (over D.A (some i))) = fun i => subst v (D.A i) :=
    funext fun _ => subst_rename_some hw _
  unfold s' at hne
  rw [subst_rename_some hw,subst_mul hv',subst_comp_subst_apply h₄ hv'] at hne
  have hu := D.sound v hv (left_ne_zero_of_mul hne) (Triangular.old_equation hw hg)
  apply hr _ (fun i => constantCoeff_subst_eq_zero hw' hw (h₀ i))
  · rw [hY]
    exact right_ne_zero_of_mul hne
  · rw [← subst_comp_subst_apply h₂ hw']
    exact Triangular.new_equation hg
  rw [hY]
  exact hu

end UniqueCFT.Rigidity.Approx
end
