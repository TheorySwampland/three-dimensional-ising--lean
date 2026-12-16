module

public import UniqueCFT.Analysis.Rigidity.Arc.Residue
public import UniqueCFT.Analysis.Rigidity.Arc.CurveBranch
public import UniqueCFT.Analysis.Rigidity.Arc.ArcOrder
public import UniqueCFT.Analysis.Rigidity.Arc.Local

/-! The finite complex jet criterion for integral dependence.
In a chart witnessing failure of dependence, all the equations
acquire an extra factor in the maximal ideal. A curve through the
closed point and a finite quotient of its normalization separate
the distinguished element from every equation at once. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open IsLocalRing

variable {R ι : Type} [CommRing R] [Algebra ℂ R] [IsLocalRing R]
    {f : ι → R} {h : R}

/-- The closed point is itself a jet of order zero. -/
theorem Residual.point (hr : Residual ℂ R) :
    ∃ φ : R →ₐ[ℂ] Jet ℂ 0, IsLocalHom φ ∧ ∀ x ∈ maximalIdeal R, φ x = 0 := by
  let u := (residue R).comp (algebraMap ℂ R)
  have hs : Function.Surjective u := by
    intro y
    obtain ⟨x,rfl⟩ := residue_surjective y
    obtain ⟨c,hc⟩ := hr x
    rw [← residue_eq_zero_iff,map_sub,sub_eq_zero] at hc
    exact ⟨c,hc.symm⟩
  let e := RingEquiv.ofBijective u ⟨u.injective,hs⟩
  let v := (algebraMap ℂ (Jet ℂ 0)).comp (e.symm.toRingHom.comp (residue R))
  let φ : R →ₐ[ℂ] Jet ℂ 0 := {v with
    commutes' := fun c => congrArg (algebraMap ℂ (Jet ℂ 0)) (e.symm_apply_apply c)}
  have hz (x : R) (hx : x ∈ maximalIdeal R) : φ x = 0 := by
    change algebraMap ℂ (Jet ℂ 0) (e.symm (residue R x)) = 0
    rw [(residue_eq_zero_iff x).mpr hx,map_zero,map_zero]
  refine ⟨φ,⟨?_⟩,hz⟩
  intro x hx
  by_contra hn
  exact hx.ne_zero (hz x hn)

theorem dependent_of_jets [IsDomain R] [IsNoetherianRing R] [Finite ι]
    (hr : Residual ℂ R)
    (ht : ∀ n : ℕ, ∀ φ : R →ₐ[ℂ] Jet ℂ n, IsLocalHom φ →
      (∀ i, φ (f i) = 0) → φ h = 0) : Dependent f h := by
  by_cases he : h = 0
  · exact ⟨0,by rw [he,pow_one]; exact zero_mem _⟩
  by_contra hd
  have hn : ¬ IsUnit h := by
    intro hu
    obtain ⟨φ,hl,hz⟩ := hr.point
    apply (hu.map φ).ne_zero
    refine ht 0 φ hl fun i => hz _ ?_
    change ¬ IsUnit (f i)
    intro hi
    apply hd
    refine ⟨0,?_⟩
    rw [pow_zero,mul_one,(Ideal.span (Set.range f)).eq_top_of_isUnit_mem
      (Ideal.subset_span (Set.mem_range_self i)) hi]
    exact Submodule.mem_top
  obtain ⟨A,hA,aA,dA,lA,nA,φ,hφ,rA,hz,hu,hs⟩ := bad_chart hr he hn hd
  obtain ⟨B,hB,aB,dB,vB,ψ,hψ,hb,_,rb⟩ := curve_branch rA hz hu
  obtain ⟨n,χ,hχ,_,hc,hm⟩ := separating_jet rb hb
  let u := χ.comp (ψ.comp φ)
  have hl : IsLocalHom u := ⟨fun x hx => isUnit_of_map_unit φ x
    (isUnit_of_map_unit ψ _ (isUnit_of_map_unit χ _ hx))⟩
  apply hc
  apply ht n u hl
  intro i
  obtain ⟨y,hy,hi⟩ := hs i
  have hw : ψ y ∈ maximalIdeal B := fun hu => hy (isUnit_of_map_unit ψ y hu)
  change φ (f i) = _ at hi
  change χ (ψ (φ (f i))) = 0
  rw [hi,map_mul]
  exact hm _ hw

end UniqueCFT.Rigidity.Arc
end
