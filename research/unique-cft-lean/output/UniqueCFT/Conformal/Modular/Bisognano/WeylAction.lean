module

public import UniqueCFT.Conformal.Spectrum.Translation
public import UniqueCFT.Conformal.Spectrum.Boost
public import UniqueCFT.Field.Spectrum.Gram

/-! A physical spacetime action determines the unitary relabeling
the real scalar tests. Composition is exact, including the vacuum,
so there is no projective phase in the Weyl relations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open UniqueCFT.Geometry GNS.Spectrum

/-- The action on the magnetic field is pullback by the inverse
spacetime transformation, expressed in null coordinates. -/
def Implements (R : WightmanFamily 2) (U : Wedge.Motion (GNS.space R))
    (g : Wedge.Point → Wedge.Point) : Prop :=
  ∃ (e : Point 2 ≃ₜ Point 2) (σ : RealTest ≃ RealTest),
    Edge.Relabel R U σ ∧ (∀ x, Diamond.nullFrame (e x) = g (Diamond.nullFrame x)) ∧
    ∀ f x, σ f (e x) = f x

namespace Implements

variable {R : WightmanFamily 2} {U V : Wedge.Motion (GNS.space R)}
    {g k : Wedge.Point → Wedge.Point}

theorem mul (hu : Implements R U g) (hv : Implements R V k) :
    Implements R (U * V) (g ∘ k) := by
  obtain ⟨e, σ, hσ, he, hs⟩ := hu
  obtain ⟨f, τ, hτ, hf, ht⟩ := hv
  refine ⟨f.trans e, τ.trans σ, ?_, ?_, ?_⟩
  · intro w
    change U (V (GNS.vector R w)) = _
    rw [hτ, hσ, List.map_map]
    rfl
  · intro x
    change Diamond.nullFrame (e (f x)) = _
    rw [he, hf]
    rfl
  · intro w x
    change σ (τ w) (e (f x)) = _
    rw [hs, ht]

theorem eq (hu : Implements R U g) (hv : Implements R V k)
    (h : ∀ x, g x = k x) : U = V := by
  obtain ⟨e, σ, hσ, he, hs⟩ := hu
  obtain ⟨f, τ, hτ, hf, ht⟩ := hv
  have hef (x : Point 2) : e x = f x :=
    Diamond.nullFrame.injective ((he x).trans ((h _).trans (hf x).symm))
  have heq : σ = τ := by
    apply Equiv.ext
    intro w
    apply SchwartzMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [hs, hef, ht]
  apply LinearIsometryEquiv.ext
  refine (Wick.total_words R).induction (P := fun x => U x = V x)
    (isClosed_eq U.continuous V.continuous) (fun w => ?_) (by rw [map_zero, map_zero])
    (fun _ _ ha hb => by rw [map_add, map_add, ha, hb])
    (fun _ _ ha => by rw [map_smul, map_smul, ha])
  rw [hσ, hτ, heq]

theorem vacuum (hu : Implements R U g) : U (GNS.vacuum R) = GNS.vacuum R := by
  obtain ⟨_, _, hσ, _, _⟩ := hu
  exact hσ []

theorem image (hu : Implements R U g) (O : Set Wedge.Point) :
    Wedge.conjugate U (Edge.localAlg R (Diamond.nullFrame ⁻¹' O)) =
      Edge.localAlg R (Diamond.nullFrame ⁻¹' (g '' O)) := by
  obtain ⟨e, σ, hσ, he, hs⟩ := hu
  have hset : Diamond.nullFrame ⁻¹' (g '' O) = e '' (Diamond.nullFrame ⁻¹' O) := by
    ext x
    constructor
    · rintro ⟨p, hp, hpx⟩
      refine ⟨Diamond.nullFrame.symm p, by simpa using hp, Diamond.nullFrame.injective ?_⟩
      rwa [he, ContinuousLinearEquiv.apply_symm_apply]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, hy, (he y).symm⟩
  rw [hset]
  refine hσ.localAlg fun f => Edge.supported_precompose e ?_
  intro x
  simpa only [Homeomorph.apply_symm_apply] using hs f (e.symm x)

variable (R)

theorem translation (p : Wedge.Point) :
    Implements R (GNS.translationUnitary R (Diamond.nullFrame.symm p)) (fun x => x + p) := by
  let a := Diamond.nullFrame.symm p
  refine ⟨Homeomorph.addRight a, Edge.translateLetter a, Edge.translation_relabel _ _, ?_, ?_⟩
  · intro x
    change Diamond.nullFrame (x + Diamond.nullFrame.symm p) = _
    rw [map_add, ContinuousLinearEquiv.apply_symm_apply]
  · intro f x
    change GNS.shift a f (x+a) = _
    rw [GNS.shift_apply, add_sub_cancel_right]

theorem boost {r : ℝ} (hr : 0 < r) :
    Implements R (boostUnitary R 0 (Real.log r)) (Wedge.boost r) := by
  let t := Real.log r
  refine ⟨(Diamond.boostEquiv 0 t).toHomeomorph, Edge.boostLetter 0 t,
    Edge.boost_relabel _ _ _, ?_, ?_⟩
  · intro x
    change Diamond.nullFrame (Diamond.boostEquiv 0 (Real.log r) x) = _
    rw [Edge.boost_nullFrame, Real.exp_log hr]
  · intro f x
    change Diamond.boostTest 0 t f (Diamond.boostEquiv 0 t x) = _
    rw [Diamond.boostTest_apply, ContinuousLinearEquiv.symm_apply_apply]

end Implements
end UniqueCFT.Modular.Bisognano
end
