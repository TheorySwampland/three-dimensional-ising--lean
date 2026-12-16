module

public import UniqueCFT.Analysis.Rigidity.Gradient.Adapted
public import UniqueCFT.Analysis.Rigidity.Gradient.Chain
import Mathlib.Data.Fintype.Option

/-! Every residue map has a coefficient subring on which it is
injective and whose constant jets enforce the formal chain rule.
The subring is selected before lifting the residue map to jets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Gradient

open MvPowerSeries Arc Approx

variable {K σ δ : Type} [Field K] [Fintype σ] [Fintype δ]

theorem Adapted.transport {ρ : MvPowerSeries σ ℂ →+* K} {A : Subring (MvPowerSeries δ ℂ)}
    (b : MvPowerSeries δ ℂ →+* MvPowerSeries σ ℂ) (a : σ → MvPowerSeries δ ℂ)
    (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ f : MvPowerSeries σ ℂ, b (subst a f) = f)
    (h : Adapted (ρ.comp b) A) : Adapted ρ (A.map b) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    exact congrArg b (h.faithful hx hy hxy)
  intro n φ hc hd
  obtain ⟨v,hv⟩ := h.test n (φ.comp b) (fun f => hc _) (fun f hf => hd _ ⟨f,hf,rfl⟩)
  refine ⟨fun i => ∑ k, Jet.project n (φ (b (pderiv k (a i)))) * v k,?_⟩
  intro f
  have he := hv (subst a f)
  simp only [Formula,pderiv_subst ha,map_sum,map_mul,RingHom.comp_apply,hb,
    Finset.sum_mul,mul_assoc] at he
  rw [Finset.sum_comm] at he
  simpa only [Formula,Finset.mul_sum] using he

def Covered (K σ : Type) [Field K] [Fintype σ] : Prop :=
  ∀ ρ : MvPowerSeries σ ℂ →+* K, ∃ A, Adapted ρ A

theorem Covered.empty [IsEmpty σ] : Covered K σ := by
  intro ρ
  refine ⟨⊤,Adapted.top ?_⟩
  intro f g h
  obtain ⟨x,rfl⟩ := C_surjective f
  obtain ⟨y,rfl⟩ := C_surjective g
  exact congrArg C ((ρ.comp C).injective h)

theorem Covered.equiv (e : δ ≃ σ) (h : Covered K δ) : Covered K σ := by
  intro ρ
  let b : MvPowerSeries δ ℂ →+* MvPowerSeries σ ℂ := (rename e).toRingHom
  obtain ⟨A,hA⟩ := h (ρ.comp b)
  refine ⟨_,Adapted.transport b (X ∘ e.symm) (fun _ => constantCoeff_X _) ?_ hA⟩
  intro f
  change rename e (subst (X ∘ e.symm) f) = _
  rw [← rename_eq_subst,rename_rename,rename_eq_subst,
    show (X ∘ (e ∘ e.symm) : σ → MvPowerSeries σ ℂ) = X from
      funext fun i => congrArg X (e.apply_symm_apply i),subst_self]
  rfl

theorem Covered.option (h : Covered K σ) : Covered K (Option σ) := by
  intro ρ
  by_cases hi : Function.Injective ρ
  · exact ⟨_,Adapted.top hi⟩
  obtain ⟨f,g,hfg,hne⟩ := Function.not_injective_iff.mp hi
  obtain ⟨m,P,u,hp,hu,he⟩ := prepare_nonzero (sub_ne_zero.mpr hne)
  let b := (shear m).symm.toAlgHom.toRingHom
  have hb (p : MvPowerSeries (Option σ) ℂ) : b (subst (shift m) p) = p := by
    rw [← shear_apply]
    exact (shear m).symm_apply_apply p
  let ψ := ρ.comp b
  have hz : ψ (fromPoly P) = 0 := by
    have ht : ψ (shear m (f-g)) = 0 := by
      rw [shear_apply]
      change ρ (b _) = 0
      rw [hb,map_sub,hfg,sub_self]
    rw [he,map_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_left (hu.map ψ).ne_zero
  obtain ⟨A,hA⟩ := h (ψ.comp (rename some).toRingHom)
  exact ⟨_,Adapted.transport b (shift m) (shift_constant m) hb (hA.extend hp hz)⟩

theorem exists_adapted (ρ : MvPowerSeries σ ℂ →+* K) : ∃ A, Adapted ρ A := by
  have h : Covered K σ := by
    refine Fintype.induction_empty_option (P := fun U _ => Covered K U) ?_ ?_ ?_ σ
    · intro U V _ e hh
      let := Fintype.ofEquiv V e.symm
      exact Covered.equiv e hh
    · exact Covered.empty
    intro U _ h
    exact Covered.option h
  exact h ρ

end UniqueCFT.Rigidity.Gradient
end
