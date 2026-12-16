module

public import UniqueCFT.Analysis.Rigidity.Gradient.Coordinates
public import UniqueCFT.Analysis.Rigidity.Gradient.Chart
public import UniqueCFT.Analysis.Rigidity.Gradient.Separating
public import UniqueCFT.Analysis.Rigidity.Gradient.Power
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! A formal function cannot divide its whole gradient at a place
where it has finite positive order. The first nonzero jet there would
have zero derivative, contradicting the characteristic zero assumption
on the residue field. The affine chart consequently gives a strict
gain of one power in the gradient ideal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Gradient

open MvPowerSeries Arc IsLocalRing

variable {σ B : Type} [Fintype σ] [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [CharZero (ResidueField B)] {h : MvPowerSeries σ ℂ}

theorem no_division (u : MvPowerSeries σ ℂ →+* B)
    (hu : u h ≠ 0) (hn : ¬ IsUnit (u h))
    (hd : ∀ i, u h ∣ u (pderiv i h)) : False := by
  obtain ⟨A,hA⟩ := exists_adapted ((residue B).comp u)
  have ha : Set.InjOn (residue B) (A.map u) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    exact congrArg u (hA.faithful hx hy hxy)
  obtain ⟨n,φ,hne,hp,hc,hf⟩ := separating_jet (A.map u) ha (u h) hu hn
  obtain ⟨v,hv⟩ := hA.test n (φ.comp u) (fun f => hc _) (fun f h => hf _ ⟨f,h,rfl⟩)
  apply hne
  apply Jet.separate hp
  have ht := hv h
  rw [Formula,RingHom.comp_apply] at ht
  rw [ht]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨q,hq⟩ := hd i
  rw [RingHom.comp_apply,hq,map_mul,map_mul,hp,zero_mul,zero_mul]

theorem formal_gradient (hz : constantCoeff h = 0) :
    ∃ n : ℕ, h^n ∈ (Ideal.span (Set.range (fun i => pderiv i h)))^(n+1) := by
  have : IsDomain (MvPowerSeries σ ℂ) := NoZeroDivisors.to_isDomain _
  by_cases hh : h = 0
  · exact ⟨1,by rw [hh,pow_one]; exact zero_mem _⟩
  have hn : ¬ IsUnit h := by rw [isUnit_iff_constantCoeff,hz]; exact not_isUnit_zero
  apply power_of_unit hh hn
  by_contra he
  obtain ⟨B,b,hB,hd,hc,u,hu,hn',hf⟩ := bad_chart hh he
  exact no_division u hu hn' hf

end UniqueCFT.Rigidity.Gradient
end
