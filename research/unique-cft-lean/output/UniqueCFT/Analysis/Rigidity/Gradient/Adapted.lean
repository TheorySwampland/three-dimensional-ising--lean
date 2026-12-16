module

public import UniqueCFT.Analysis.Rigidity.Gradient.Polynomial
public import UniqueCFT.Analysis.Rigidity.Approx.PowerDivision

/-! Choose coefficients that survive specialization. A distinguished
relation in the residue kernel lets us reduce every series modulo a
sufficiently high power to a polynomial in one coordinate. Its discarded
part and all first derivatives vanish on the required jet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Gradient

open MvPowerSeries Arc Approx IsLocalRing

variable {K σ : Type} [Field K] [Fintype σ] {n : ℕ}

structure Adapted (ρ : MvPowerSeries σ ℂ →+* K) (A : Subring (MvPowerSeries σ ℂ)) : Prop where
  faithful : Set.InjOn ρ A
  test : ∀ (n : ℕ) (φ : MvPowerSeries σ ℂ →+* Jet K (n+1)),
    (∀ f, Jet.constant K (n+1) (φ f) = ρ f) →
    (∀ f ∈ A, Jet.dot n (φ f) = 0) → ∃ v, ∀ f, Formula φ v f

theorem Adapted.top {ρ : MvPowerSeries σ ℂ →+* K} (h : Function.Injective ρ) :
    Adapted ρ ⊤ := by
  refine ⟨h.injOn,fun n φ _ ht => ⟨0,fun f => ?_⟩⟩
  simpa only [Formula,Pi.zero_apply,mul_zero,Finset.sum_const_zero] using
    ht f (Subring.mem_top f)

theorem Formula.high (φ : MvPowerSeries σ ℂ →+* Jet K (n+1)) (v : σ → Jet K n)
    {g : MvPowerSeries σ ℂ} (hg : Jet.constant K (n+1) (φ g) = 0)
    (q : MvPowerSeries σ ℂ) : Formula φ v (q*g^(n+2)) := by
  have hp : φ g ^ (n+2) = 0 := Jet.constant_pow_zero hg
  have hh : Jet.project n (φ g)^(n+1) = 0 :=
    Jet.constant_pow_zero (by rw [Jet.project,Jet.constant_truncate,hg])
  rw [Formula,map_mul,map_pow,hp,mul_zero,map_zero]
  symm
  apply Finset.sum_eq_zero
  intro i _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,pderiv_pow]
  simp only [map_add,map_mul,map_pow,hp,zero_mul,add_zero,
    show n+2-1=n+1 from rfl,hh,mul_zero]

theorem Adapted.extend {ρ : MvPowerSeries (Option σ) ℂ →+* K}
    {A : Subring (MvPowerSeries σ ℂ)}
    (h : Adapted (ρ.comp (rename some).toRingHom) A)
    {P : Polynomial (MvPowerSeries σ ℂ)} (hp : P.IsDistinguishedAt (maximalIdeal _))
    (he : ρ (fromPoly P) = 0) :
    Adapted ρ (A.map (rename some).toRingHom) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hab
    exact congrArg _ (h.faithful ha hb hab)
  intro n φ hc hd
  obtain ⟨v,hv⟩ := h.test n (φ.comp (rename some).toRingHom)
    (fun f => hc _) (fun f hf => hd _ ⟨f,hf,rfl⟩)
  let u : Option σ → Jet K n := fun i => i.elim (Jet.dot n (φ (X none))) v
  refine ⟨u,fun f => ?_⟩
  obtain ⟨ha,hb⟩ := axis_power hp rfl (n+2)
  obtain ⟨q,p,hq,_⟩ := division_poly f ha hb
  rw [hq]
  exact (Formula.high φ u ((hc _).trans he) q).add (Formula.polynomial φ u rfl hv p)

end UniqueCFT.Rigidity.Gradient
end
