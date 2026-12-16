module

public import UniqueCFT.Analysis.Rigidity.Approx.Resolution
public import UniqueCFT.Analysis.Rigidity.Approx.ConvShear
public import UniqueCFT.Analysis.Rigidity.Approx.ConvRename

/-! Compose the map back to the original variables with the chosen
change of coordinates. No derivative comparison is needed for this
map, since the triangular equations remain in the new variables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {ι σ τ δ : Type} {F : ι → MvPowerSeries σ ℂ}
    {Z : σ → MvPowerSeries τ ℂ}

theorem Resolution.empty [Finite σ] (hz : ∀ i, constantCoeff (Z i) = 0)
    (hF : ∀ i, F i = 0) : Nonempty (Resolution F Z) := by
  have hh := hasSubst_of_constantCoeff_zero hz
  refine ⟨⟨σ,0,Fin.elim0,⟨Fin.elim0,fun i => Fin.elim0 i⟩,Z,
    ⟨hz,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,X,Conv.X,constantCoeff_X,
    fun i => subst_X hh i,1,Conv.one,?_,?_⟩⟩
  · rw [← substAlgHom_apply hh,map_one]
    exact one_ne_zero
  intro w hw _ _ i
  have ht := hasSubst_of_constantCoeff_zero hw
  simp only [hF,subst_X ht,← substAlgHom_apply ht,map_zero]

theorem Resolution.pull [Finite σ] [Finite δ]
    {G : ι → MvPowerSeries δ ℂ} {Y : δ → MvPowerSeries τ ℂ} (D : Resolution G Y)
    (a : σ → MvPowerSeries δ ℂ) (ha : ∀ i, Conv (a i))
    (h₀ : ∀ i, constantCoeff (a i) = 0)
    (hY : ∀ i, subst Y (a i) = Z i) (hG : ∀ i, G i = subst a (F i)) :
    Nonempty (Resolution F Z) := by
  have hh := hasSubst_of_constantCoeff_zero D.centered
  have ht := hasSubst_of_constantCoeff_zero h₀
  refine ⟨⟨D.vars,D.n,D.g,D.j,D.W,D.triangle,fun i => subst D.A (a i),
    fun i => (ha i).subst D.conv D.centered,
    fun i => constantCoeff_subst_eq_zero hh D.centered (h₀ i),?_,D.s,D.conv_s,D.ne,?_⟩⟩
  · intro i
    rw [subst_comp_subst_apply hh (hasSubst_of_constantCoeff_zero D.triangle.centered),
      funext D.lift,hY]
  intro w hw hs hg i
  have hw' := hasSubst_of_constantCoeff_zero hw
  have he := D.sound w hw hs hg i
  have hk := hasSubst_of_constantCoeff_zero (fun k => constantCoeff_subst_eq_zero hw' hw (D.centered k))
  rw [hG,subst_comp_subst_apply ht hk] at he
  simpa only [subst_comp_subst_apply hh hw'] using he

def Resolvable (σ τ : Type) : Prop :=
  ∀ {ι : Type} [Finite ι] (F : ι → MvPowerSeries σ ℂ) (Z : σ → MvPowerSeries τ ℂ),
    (∀ i, Conv (F i)) → (∀ j, constantCoeff (Z j) = 0) → (∀ i, subst Z (F i) = 0) →
      Nonempty (Resolution F Z)

theorem Resolvable.empty [IsEmpty σ] : Resolvable σ τ := by
  intro ι _ F Z _ hz hr
  apply Resolution.empty hz
  intro i
  obtain ⟨c,hc⟩ := C_surjective (F i)
  have he := hr i
  rw [← hc,subst_C] at he
  exact hc.symm.trans (by rw [C_injective (by simpa using he : (C c : MvPowerSeries τ ℂ) = C 0),map_zero])

theorem Resolvable.equiv [Finite δ] (e : δ ≃ σ) (h : Resolvable δ τ) :
    Resolvable σ τ := by
  let := Finite.of_equiv δ e
  intro ι _ F Z hf hz hr
  let a : σ → MvPowerSeries δ ℂ := fun i => X (e.symm i)
  let y := fun i => Z (e i)
  have hy : ∀ i, constantCoeff (y i) = 0 := fun i => hz _
  have he : ∀ i, subst y (a i) = Z i := fun i => by
    rw [show a i = X (e.symm i) from rfl,subst_X (hasSubst_of_constantCoeff_zero hy)]
    exact congrArg Z (e.apply_symm_apply i)
  have h₀ : ∀ i, constantCoeff (a i) = 0 := fun _ => constantCoeff_X _
  have ha : ∀ i, Conv (a i) := fun _ => Conv.X _
  obtain ⟨D⟩ := h (fun i => subst a (F i)) y
    (fun i => (hf i).subst ha h₀) hy (fun i => by
      rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h₀)
        (hasSubst_of_constantCoeff_zero hy),funext he,hr])
  exact D.pull a ha h₀ he (fun _ => rfl)

theorem Resolution.unshear [Finite σ]
    {F : ι → MvPowerSeries (Option σ) ℂ} {Z : Option σ → MvPowerSeries τ ℂ}
    (m : σ → ℕ) (hz : ∀ i, constantCoeff (Z i) = 0)
    (D : Resolution (fun i => shear m (F i)) (fun j => subst Z (unshift m j))) :
    Nonempty (Resolution F Z) := by
  refine D.pull (shift m) ?_ (shift_constant m) ?_ (fun i => shear_apply m _)
  · intro i
    rw [← shear_X]
    exact (Conv.X _).shear _
  intro i
  rw [← subst_comp_subst_apply (unshift_has m) (hasSubst_of_constantCoeff_zero hz),
    ← unshear_apply,← shear_X,AlgEquiv.symm_apply_apply,subst_X (hasSubst_of_constantCoeff_zero hz)]

end UniqueCFT.Rigidity.Approx
end
