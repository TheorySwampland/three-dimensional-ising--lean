module

public import UniqueCFT.Analysis.Rigidity.Approx.ConvRename
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! Treat the source coordinates as extra unknowns. A polynomial
over the convergent series ring becomes a convergent series in the
source coordinates and the translated polynomial variables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx.WithParameters

open MvPowerSeries

variable {τ I : Type} [Finite τ]

def parameter (τ I : Type) [Finite τ] :
    convergent τ →+* MvPowerSeries (τ ⊕ I) ℂ :=
  (rename (Sum.inl : τ → τ ⊕ I)).toRingHom.comp (convergent τ).val.toRingHom

def augment (a : I → ℂ) :
    MvPolynomial I (convergent τ) →+* MvPowerSeries (τ ⊕ I) ℂ :=
  MvPolynomial.eval₂Hom (parameter τ I) (fun i => X (.inr i) + C (a i))

theorem conv (a : I → ℂ) (p : MvPolynomial I (convergent τ)) :
    Conv (augment a p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [augment,MvPolynomial.eval₂Hom_C]
    exact Conv.rename _ c.property
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul]
    apply hp.mul
    rw [augment,MvPolynomial.eval₂Hom_X']
    exact (Conv.X _).add (Conv.C _)

variable [Finite I] {w : τ ⊕ I → MvPowerSeries τ ℂ}

theorem parameter_subst (hw : ∀ i, constantCoeff (w i) = 0)
    (ht : ∀ t, w (.inl t) = X t) (c : convergent τ) :
    subst w (parameter τ I c) = c.val := by
  have hs := hasSubst_of_constantCoeff_zero hw
  change subst w (rename (Sum.inl : τ → τ ⊕ I) c.val) = _
  rw [rename_eq_subst,subst_comp_subst_apply (HasSubst.X_comp _) hs]
  have he : (fun t : τ => subst w ((X ∘ (Sum.inl : τ → τ ⊕ I)) t :
      MvPowerSeries (τ ⊕ I) ℂ)) = X :=
    funext fun t => (subst_X hs (.inl t)).trans (ht t)
  rw [he,subst_self]
  rfl

theorem recover (hw : ∀ i, constantCoeff (w i) = 0)
    (ht : ∀ t, w (.inl t) = X t) (a : I → ℂ) (p : MvPolynomial I (convergent τ)) :
    subst w (augment a p) =
      MvPolynomial.eval₂Hom (convergent τ).val.toRingHom
        (fun i => w (.inr i) + C (a i)) p := by
  have hs := hasSubst_of_constantCoeff_zero hw
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [augment,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C]
    exact parameter_subst hw ht c
  | add p q hp hq => rw [map_add,subst_add hs,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,subst_mul hs,hp,map_mul, MvPolynomial.eval₂Hom_X',
      augment,MvPolynomial.eval₂Hom_X',subst_add hs,subst_X hs,subst_C]

/-- Center all the polynomial variables without changing the source. -/
def centered (x : I → MvPowerSeries τ ℂ) : τ ⊕ I → MvPowerSeries τ ℂ :=
  Sum.elim X (fun i => x i - C (constantCoeff (x i)))

omit [Finite τ] [Finite I] in
theorem centered_zero (x : I → MvPowerSeries τ ℂ) :
    ∀ i, constantCoeff (centered x i) = 0 := by
  rintro (i|i)
  · exact constantCoeff_X i
  change constantCoeff (x i - C (constantCoeff (x i))) = 0
  rw [map_sub,constantCoeff_C,sub_self]

theorem centered_eval (x : I → MvPowerSeries τ ℂ) (p : MvPolynomial I (convergent τ)) :
    subst (centered x) (augment (fun i => constantCoeff (x i)) p) =
      MvPolynomial.eval₂Hom (convergent τ).val.toRingHom x p := by
  rw [recover (centered_zero x) (fun _ => rfl)]
  exact congrArg (fun y => MvPolynomial.eval₂Hom (convergent τ).val.toRingHom y p)
    (funext fun i => sub_add_cancel (x i) (C (constantCoeff (x i))))

end UniqueCFT.Rigidity.Approx.WithParameters
end
