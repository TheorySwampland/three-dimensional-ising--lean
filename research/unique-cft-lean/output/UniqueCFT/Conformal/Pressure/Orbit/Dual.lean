module

public import UniqueCFT.Conformal.Pressure.Orbit.Model
public import UniqueCFT.Conformal.Pressure.Orbit.Separation

/-! The symplectic complement in the support is the real space of
the opposite compression. This is enough for all dual resolvents,
without identifying the commutant of the compression as an algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Orbit

open PulseWord.Algebra PulseWord.Algebra.Amplification PulseWord.Algebra.FiniteChain
open UniqueCFT.Modular
open scoped InnerProductSpace

open ClosedSubmodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H}

private theorem inner_compress_left (c : Corner M Ω) (X : H →L[ℂ] H) (u v : c.K) :
    ⟪c.compress X u,v⟫_ℂ = ⟪X u.val,v.val⟫_ℂ := by
  rw [← inner_conj_symm (𝕜 := ℂ) _ v, c.inner_compress, inner_conj_symm]

private theorem compress_self (c : Corner M Ω) {X : H →L[ℂ] H}
    (hx : IsSelfAdjoint X) : IsSelfAdjoint (c.compress X) :=
  (c.star_compress X).trans (congrArg c.compress hx.star_eq)

private theorem symplectic_lift (c : Corner M Ω) {u : c.K}
    (h : u ∈ (localSpace c.algebra c.point).symplComp) :
    u.val ∈ (localSpace M Ω).symplComp := by
  apply mem_symplComp_iff.mpr
  intro x hx
  refine closure_minimal ?_ (isClosed_eq (show Continuous
    (fun z => (⟪z,u.val⟫_ℂ).im) by fun_prop) continuous_const) hx
  rintro _ ⟨X,hX,hx,rfl⟩
  have he := mem_symplComp_iff.mp h _ (selfAdjoint_mem (c.mem hX) (compress_self c hx) c.point)
  rw [inner_compress_left] at he
  exact he

private theorem opposite_space (c : Corner M Ω) (hc : c.K ≤ Support.orbit M Ω)
    (B : VonNeumannAlgebra c.K) (hb : ∀ Y ∈ M.commutant, c.compress Y ∈ B)
    (ha : B ≤ c.algebra.commutant) :
    localSpace B c.point = (localSpace c.algebra c.point).symplComp := by
  have hle := (localSpace_mono ha c.point).trans (commutant_le c.algebra c.point)
  refine le_antisymm hle ?_
  intro v hv
  let L := localSpace B c.point
  let u := v - proj L v
  have hu : u ∈ (localSpace c.algebra c.point).symplComp :=
    (localSpace c.algebra c.point).symplComp.sub_mem hv (hle (proj_mem L v))
  have hp : u ∈ Lᗮ := by
    rw [show u = proj Lᗮ v from (proj_perp L v).symm]
    exact proj_mem _ _
  have hz : u.val = 0 := by
    apply separate (hc u.property) (symplectic_lift c hu)
    intro Y hy hs
    have ht := (L.mem_orthogonal _).mp hp _
      (selfAdjoint_mem (hb Y hy) (compress_self c hs) c.point)
    rw [inner_real_eq_re_inner, inner_compress_left] at ht
    exact ht
  have hz' : v - proj L v = 0 := Subtype.ext hz
  exact proj_eq_self.mp (sub_eq_zero.mp hz').symm

/-- Every dual resolvent can be evaluated before either compression. -/
theorem dual_resValue (M : VonNeumannAlgebra H) (Ω : H)
    (x : (Support.corner M Ω).K) {t : ℝ} (ht : 0 < t) :
    Logarithm.resValue (standard (Support.corner M Ω).cyclic (Support.corner M Ω).dual).symplComp
      x t = ⨆ X : ↥M.commutant, 2 * (⟪x.val,X.val Ω⟫_ℂ).re -
        (t * ‖X.val Ω‖ ^ 2 + ‖star X.val Ω‖ ^ 2) := by
  let c := Support.corner M Ω
  obtain ⟨B,h,h',hb,hg,he⟩ := exists_model M.commutant Ω c.K
    (Support.space_commutant M Ω).symm c.home
  have ha : B ≤ c.algebra.commutant :=
    hg c.algebra.commutant fun _ hy => Support.compress_dual M Ω hy
  have hv : standard h h' = (standard c.cyclic c.dual).symplComp :=
    StandardSubspace.ext (opposite_space c inf_le_left B hb ha)
  exact (congrArg (fun U => Logarithm.resValue U x t) hv.symm).trans (he x ht)

end UniqueCFT.Entropy.Pressure.Orbit
end

